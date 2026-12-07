#!/bin/bash
# Pack the finished trees (and the cut-off originals) into one archive and upload it to an S3 bucket,
# so it can be downloaded to a laptop / external drive before the machine is shut down.
# Needs the machine to have the chess218-s3 role (see SAVING.md).  Usage: bash save.sh BUCKET
cd "$(dirname "$0")"; ROOT=$PWD; B=$1
[ -z "$B" ] && { echo "usage: bash save.sh BUCKET"; exit 1; }
if [ "$2" != "fg" ]; then setsid nohup bash "$ROOT/save.sh" "$B" fg > save.log 2>&1 < /dev/null & echo "started; progress in $ROOT/save.log"; exit; fi
set -e
echo "== $(date) packing"
REV=$(git rev-parse --short HEAD); echo "$REV" > lean/Bound/data218/CODE_VERSION.txt
tar -czf ~/trees218.tar.gz -C "$ROOT" lean/Bound/data218 uncut 2>/dev/null || tar -czf ~/trees218.tar.gz -C "$ROOT" lean/Bound/data218
sha256sum ~/trees218.tar.gz | tee ~/trees218.sha256
ls -la ~/trees218.tar.gz
echo "== $(date) uploading"
command -v aws >/dev/null || sudo snap install aws-cli --classic
aws s3 cp ~/trees218.tar.gz s3://$B/trees218.tar.gz --only-show-errors
aws s3 cp ~/trees218.sha256 s3://$B/trees218.sha256 --only-show-errors
echo "== DONE $(date): uploaded to s3://$B/"
