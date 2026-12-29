"""Rebuild three pinned numeric application tables in a research workspace."""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import sys

from pwo import datasets, domains
from pwo.common import check, read, write
from air.prepare import SOURCE as AIR
from electricity.prepare import SOURCE as POWER
from wearable.prepare import URL, SHA256

HERE = Path(__file__).resolve().parent
SOURCES = dict(air=AIR,electricity=POWER,wearable=dict(
    description="Activity records from 30 smartphone users",
    citation="UCI doi:10.24432/C54S4K", terms="CC BY 4.0",url=URL,sha256=SHA256))


def prepare(work):
    base = work/"applications"
    cfg = read(HERE/"application-branches.json")
    check(not (work/domains.CONFIG).exists() or read(work/domains.CONFIG)==cfg,
          "A different registry is already present")
    def run(name):
        out = base/name
        if not (out/"study-data.json").exists():
            check(out.resolve()==out and not (out/"python-study.json").exists(),"Incomplete local inputs")
            archive = datasets.collect(dict(datasets=SOURCES),name)["path"]
            args = [archive,out] if name=="wearable" else [out,"--archive",archive]
            subprocess.run([sys.executable,"-B",HERE/name/"prepare.py",*args],check=True)
        expected = read(HERE/"shared"/(name+".json"))["table"]
        from pwo import python_research
        actual,_ = python_research._inputs(out)
        check(expected==actual,"Table mismatch in "+name)
    with ThreadPoolExecutor(max_workers=3) as pool:
        list(pool.map(run,sorted(cfg["branches"])))
    write(work/domains.CONFIG,cfg)
    print("Verified all application tables.")


if __name__=="__main__":
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("workspace",type=Path)
    prepare(parser.parse_args().workspace.resolve())
