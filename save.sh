#!/bin/bash
# Copy the proof's tree files off the machine: only the files the proof uses, compressed and streamed
# straight to an S3 bucket (no local copy needed). Optional second archive: Lean's build results.
# Needs the machine to have the chess218-s3 role (see SAVING.md).
# Usage: bash save.sh BUCKET [--with-build]     Progress: save.log
cd "$(dirname "$0")"; ROOT=$PWD; B=$1
[ -z "$B" ] && { echo "usage: bash save.sh BUCKET [--with-build]"; exit 1; }
if [ "$2" != "fg" ] && [ "$3" != "fg" ]; then setsid nohup bash "$ROOT/save.sh" "$B" "${2:-x}" fg > save.log 2>&1 < /dev/null & echo "started; progress in $ROOT/save.log"; exit; fi
set -e; set -o pipefail
command -v aws >/dev/null || sudo snap install aws-cli --classic
echo "== $(date) listing the files the proof uses"
git rev-parse --short HEAD > lean/Bound/data218/CODE_VERSION.txt
python3 - > proof_files.txt <<'PY'
import os
D = "lean/Bound/data218"; out = [f"{D}/CODE_VERSION.txt"]
for k in range(64):
    if os.path.exists(f"{D}/t{k}.ctree"): out.append(f"{D}/t{k}.ctree"); continue
    jobs = open(f"{D}/t{k}.top.jobs").read().rstrip("\n").split("\n")
    out += [f"{D}/t{k}.top.ctree", f"{D}/t{k}.top.jobs"] + [f"{D}/t{k}.c{i}.ctree" for i in range(len(jobs))]
missing = [f for f in out if not os.path.exists(f)]
assert not missing, f"missing: {missing[:5]}"
print("\n".join(out))
PY
SZ=$(tr "\n" "\0" < proof_files.txt | du -cb --files0-from=- | tail -1 | cut -f1)
echo "$(wc -l < proof_files.txt) files, $((SZ/1000000)) MB before compression"
echo "== $(date) streaming trees218.tar.gz to s3://$B/"
tar -cf - -T proof_files.txt | gzip -6 | tee >(sha256sum | sed 's|-|trees218.tar.gz|' > ~/trees218.sha256) | aws s3 cp - s3://$B/trees218.tar.gz --expected-size $SZ --only-show-errors
sleep 2; cat ~/trees218.sha256; aws s3 cp ~/trees218.sha256 s3://$B/trees218.sha256 --only-show-errors
if [ "$2" = "--with-build" ]; then
  echo "== $(date) streaming lean-build.tar.gz (Lean's compiled results, for instant opening in VS Code)"
  BSZ=$(du -sb lean/.lake/build/lib | cut -f1)
  tar -cf - -C lean .lake/build/lib | gzip -6 | tee >(sha256sum | sed 's|-|lean-build.tar.gz|' > ~/lean-build.sha256) | aws s3 cp - s3://$B/lean-build.tar.gz --expected-size $BSZ --only-show-errors
  sleep 2; cat ~/lean-build.sha256; aws s3 cp ~/lean-build.sha256 s3://$B/lean-build.sha256 --only-show-errors
fi
echo "== DONE $(date): uploaded to s3://$B/"
aws s3 ls s3://$B/ --human-readable
