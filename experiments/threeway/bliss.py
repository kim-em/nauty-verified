"""All graphs up to 512 vertices in four published bliss benchmark archives."""
import hashlib
from pathlib import Path
import urllib.request
import zipfile

ARCHIVES = {
    "ag": "b6da1b2d788a657042c69fc087775492b8fd917d7af1ce89ea765921c42c2ea4",
    "cfi": "f16e0d605f42626089e418e395294d180c770c88bcc8378d7e23bbf37239ef66",
    "mz": "ab8650d7c8f4f534cdecb7bccfef87051d5dee86c8bb6d400ec1dcf5c5ac8a9c",
    "triang": "26c7330b7a6dab5d6e7d7572f053a59e72bcc99a8fa689f599774c62e701b278",
}


def cases(cache):
    cache.mkdir(parents=True, exist_ok=True)
    graphs = []
    for family, digest in ARCHIVES.items():
        archive = cache / (family + ".zip")
        if not archive.exists():
            url = f"https://users.aalto.fi/~tjunttil/bliss/benchmarks/{family}.zip?archive=1"
            with urllib.request.urlopen(url, timeout=60) as response:
                data = response.read()
            if hashlib.sha256(data).hexdigest() != digest:
                raise ValueError(f"download hash mismatch for {family}")
            archive.write_bytes(data)
        if hashlib.sha256(archive.read_bytes()).hexdigest() != digest:
            raise ValueError(f"archive hash mismatch for {family}")
        with zipfile.ZipFile(archive) as z:
            for member in sorted(z.namelist()):
                if member.endswith("/"):
                    continue
                header, *lines = z.read(member).splitlines()
                kind, fmt, size, count = header.split()
                n = int(size)
                if n > 512:
                    continue
                if (kind,fmt) != (b"p",b"edge") or int(count) != len(lines):
                    raise ValueError(f"invalid header in {member}")
                edges = []
                for line in lines:
                    token, a, b = line.split()
                    u,v = sorted([int(a)-1, int(b)-1])
                    if token != b"e" or not 0 <= u < v < n:
                        raise ValueError(f"invalid edge in {member}")
                    edges.append((u,v))
                if len(set(edges)) != len(edges):
                    raise ValueError(f"duplicate edge in {member}")
                words = [n, *([0]*n), len(edges), *(v for edge in sorted(edges) for v in edge)]
                data = "".join(f"{x}\n" for x in words).encode()
                graphs.append((f"bliss-{family}__{Path(member).name}", data, None))
    return graphs
