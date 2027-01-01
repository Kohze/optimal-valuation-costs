"""Run the included arithmetic checks in a fresh temporary directory.
Invoke with Python 3.11+ from the package root. Supply --lean for the
separate Lean proof checks. Excludes PDF inspection."""
from pathlib import Path
import tempfile, sys, json, shutil, subprocess
from concurrent.futures import ThreadPoolExecutor
assert __debug__
src=Path(__file__).resolve().parent
def run_one(arg):
    scratch,name=arg
    path=scratch/name
    if path.suffix=='.lean':
        cmd=['lean','+leanprover/lean4:v4.37.1',name]
    else:
        cmd=[sys.executable,'-B',name]
    result=subprocess.run(cmd,cwd=scratch,capture_output=True)
    if result.returncode:
        raise RuntimeError(name+': '+(result.stdout+result.stderr).decode('utf-8','replace')[-1800:])
    if path.suffix=='.lean':
        log=result.stdout.decode('utf-8','replace')
        assert 'sorryAx' not in log and 'declaration uses' not in log
        return name+' accepted'+(' (no sorryAx in printed dependencies)' if 'depends on axioms' in log else '')
    out=path.with_suffix('.json')
    assert out.exists(),name
    old=json.loads((src/out.name).read_text(encoding='utf-8'))
    new=json.loads(out.read_text(encoding='utf-8'))
    if old!=new:
        def equal(a,b):
            if isinstance(a,dict):return type(b)==dict and a.keys()==b.keys() and all(equal(a[k],b[k]) for k in a)
            if isinstance(a,list):return type(b)==list and len(a)==len(b) and all(equal(u,v) for u,v in zip(a,b))
            if isinstance(a,float):return abs(a-b)<=1e-10*max(1,abs(a),abs(b))
            return a==b
        assert equal(old,new),name+' output differs, review before relying on it'
        return name+' passed within numeric tolerance'
    return name+' passed (report matched)'
if __name__=='__main__':
    tests=[p.name for p in sorted(src.glob('*.py')) if p.name not in {'render.py','run_checks.py'}]
    if '--lean' in sys.argv:tests.extend(p.name for p in sorted(src.glob('*.lean')))
    with tempfile.TemporaryDirectory() as root:
        # Keep each test separate because imported modules may emit JSON too.
        jobs=[]
        for i,name in enumerate(tests):
            sub=Path(root)/str(i)
            sub.mkdir()
            for f in tests:shutil.copyfile(src/f,sub/f)
            jobs.append((sub,name))
        with ThreadPoolExecutor(max_workers=4) as pool:
            results=[pool.submit(run_one,job) for job in jobs]
            failed=False
            for result in results:
                try:print(result.result(),flush=True)
                except Exception as e:print('FAILED',e,flush=True);failed=True
            if failed:raise SystemExit(1)

