"""Adversarial bundle integrity checks; these do not replace mathematical replay."""
from pathlib import Path
from tempfile import TemporaryDirectory
import copy,hashlib
from reproduce_certificate import check_files

with TemporaryDirectory() as directory:
    root=Path(directory); source=root/'checker.py';source.write_text('original')
    manifest={'schema':'mais-certificate-bundle-v1','checker':'checker.py',
              'files':[{'path':'checker.py','sha256':hashlib.sha256(source.read_bytes()).hexdigest()}]}
    assert check_files(root,manifest)==1
    def rejected(data):
        try:check_files(root,data)
        except ValueError:return
        raise AssertionError('Invalid bundle accepted')
    source.write_text('altered');rejected(manifest);source.write_text('original')
    bad=copy.deepcopy(manifest);bad['files'].append(bad['files'][0]);rejected(bad)
    bad=copy.deepcopy(manifest);bad['files'][0]['path']='../checker.py';rejected(bad)
    bad=copy.deepcopy(manifest);bad['checker']='unlisted.py';rejected(bad)
print('PASS: intact bundle accepted; changed source, duplicate path, traversal and unpinned checker rejected')
