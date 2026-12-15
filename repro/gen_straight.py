import sys
# usage: gen.py M [CHUNK] -- ONE early require, then M straight-line 64-bit constant stores (lddw+stx = 3 slots each, no branches)
m=int(sys.argv[1]); chunk=int(sys.argv[2]) if len(sys.argv)>2 else 100
out=['import LeanSVM','','set_option maxHeartbeats 0','set_option maxRecDepth 1000000','','namespace ReproSt','open LeanSVM','open LeanSVM.Input','']
nb=(m+chunk-1)//chunk
for b in range(nb):
    out.append(f'@[inline] def b{b} (q : Ptr) : SolanaM Unit := do')
    for i in range(b*chunk,min(m,(b+1)*chunk)):
        out.append(f'  storeU64 q {8*(i%64)} {0x1122334455667788+i*0x10001}')
    out.append('')
out.append('def entrypoint (input : Ptr) : SolanaM Unit := do')
out.append('  let (acc, ix, progId) ← Input.parse1 input')
out.append('  let c ← loadU64 ix.ptr 0')
out.append('  SolanaM.require (c != 12345) 1000')
for b in range(nb): out.append(f'  b{b} (AccountView.dataPtr acc)')
out.append('end ReproSt')
open('ReproSt.lean','w').write('\n'.join(out)+'\n')
