# Saving the trees before shutting the machine down

The trees live only on the AWS machine. Copy them off before terminating it.

## 1. In CloudShell (not on the machine): make a bucket and let the machine write to it
```
ACC=$(aws sts get-caller-identity --query Account --output text); B=chess218-trees-$ACC; echo $B
aws s3 mb s3://$B --region us-east-2
aws iam create-role --role-name chess218-s3 --assume-role-policy-document '{"Version":"2012-10-17","Statement":[{"Effect":"Allow","Principal":{"Service":"ec2.amazonaws.com"},"Action":"sts:AssumeRole"}]}' >/dev/null
aws iam put-role-policy --role-name chess218-s3 --policy-name put --policy-document "{\"Version\":\"2012-10-17\",\"Statement\":[{\"Effect\":\"Allow\",\"Action\":[\"s3:PutObject\",\"s3:AbortMultipartUpload\",\"s3:ListMultipartUploadParts\"],\"Resource\":\"arn:aws:s3:::$B/*\"}]}"
aws iam create-instance-profile --instance-profile-name chess218-s3 >/dev/null
aws iam add-role-to-instance-profile --instance-profile-name chess218-s3 --role-name chess218-s3
sleep 15; aws ec2 associate-iam-instance-profile --region us-east-2 --instance-id i-0103867962b4f769a --iam-instance-profile Name=chess218-s3
```

## 2. On the machine: pack and upload
```
cd ~/chess218 && git pull -q && bash save.sh chess218-trees-<ACCOUNT>     # the name step 1 printed
#   add --with-build to also save Lean's compiled results (bigger; lets VS Code open the proof instantly)
tail -5 ~/chess218/save.log      # done when it says == DONE
```

## 3. In CloudShell: get download links (valid 24 h), open them in the browser
```
aws s3 presign s3://$B/trees218.tar.gz --expires-in 86400
aws s3 presign s3://$B/trees218.sha256 --expires-in 86400
# if you saved the build too: aws s3 presign s3://$B/lean-build.tar.gz --expires-in 86400
```
Copy `trees218.tar.gz` to the external drive. Check it in Windows Command Prompt:
`certutil -hashfile E:\trees218.tar.gz SHA256` (use the drive's letter) — it must match trees218.sha256.

## 4. Only after the copy checks out
```
aws ec2 terminate-instances --region us-east-2 --instance-ids i-0103867962b4f769a
aws s3 rb s3://$B --force
```
