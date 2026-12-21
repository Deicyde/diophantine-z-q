"""Read repository files by the paths that records were written with.

research/RELOCATION.json maps every file that the reorganization moved to its
current path, size and SHA-256 digest. Records keep their original paths; a
checker that reads files by recorded path resolves them here. A path that still
exists, or that the map does not list, is read as it is.
"""
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
MAP = ROOT / 'research' / 'RELOCATION.json'


def relocated():
    """Old path -> {'path', 'bytes', 'sha256'} for every relocated file."""
    if not MAP.is_file():
        return {}
    data = json.loads(MAP.read_text(encoding='utf-8'))
    if data.get('schema') != 'repository-path-relocation-v1':
        raise ValueError('Unknown relocation schema in ' + str(MAP))
    return data['files']


def current_path(path, files=None):
    """The current repository path of a recorded path."""
    files = relocated() if files is None else files
    entry = files.get(path)
    if entry is None or (ROOT / path).exists():
        return path
    return entry['path']


def recorded_reader():
    """A read(path) -> bytes function for repository paths as records wrote them."""
    files = relocated()
    return lambda path: (ROOT / current_path(path, files)).read_bytes()
