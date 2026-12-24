from pathlib import Path
import argparse
import json
import sys
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'solver'))
from interval_stationary_replay import verify


if __name__=='__main__':
    parser=argparse.ArgumentParser(description='Independent asymmetric stationary-box replay')
    parser.add_argument('--output',type=Path)
    args=parser.parse_args()
    report=verify(json.loads((ROOT/'certificates/third-3987-root-box.json').read_text()))
    if args.output:args.output.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))
