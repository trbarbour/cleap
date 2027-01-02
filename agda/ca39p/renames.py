"""Check our unchanged consumer after private renames in an isolated copy."""
import hashlib
import runpy
import shutil
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parents[1]
changes = runpy.run_path(str(HERE / 'ca38p/copies.py'))
root = Path('clients/CA39P/Controls.agda')


def verify(directory):
    subprocess.run(['agda', '-W', 'error', str(root)], cwd=directory, check=True)


def hashes(directory):
    return {file.name: hashlib.sha256(file.read_bytes()).hexdigest()
            for file in (directory/root.parent).glob('*.agda')}


with tempfile.TemporaryDirectory() as folder:
    dest = Path(folder)/'copy'
    dest.mkdir()
    for part in ['src', 'clients', '_build']:
        if (HERE/part).is_dir():
            shutil.copytree(HERE/part, dest/part)
    for lib in HERE.glob('*.agda-lib'):
        shutil.copy2(lib, dest/lib.name)
    verify(dest)
    # Use the landed mutation list without any of its interface additions.
    copy = object.__new__(changes['Copy'])
    copy.root = dest
    changes['renamed'](copy)
    # Replace CA37B's reflection on CA35B.Run with the public derivation
    # already supplied by CA38P. Leave each of the three selectors alone.
    copy.write('CA37B/Hidden.agda', '''{-# OPTIONS --safe --cubical-compatible #-}
module CA37B.Hidden where
open import CA38P.Reply public
''')
    verify(dest)
    assert hashes(HERE) == hashes(dest)
    print('Unchanged after private renames:', hashes(dest))
