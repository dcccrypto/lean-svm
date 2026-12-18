import sys,re,collections
c=collections.Counter(); per=collections.defaultdict(collections.Counter); none=collections.Counter(); sites=collections.Counter()
for l in open(sys.argv[1]):
    if l.startswith('##'): continue
    m=re.match(r'(\w+) (\S+) read=\S+ \S+ inits=\[(.*)\]$',l.strip())
    if not m: continue
    elf,fn,inits=m.groups(); sites[elf]+=1
    kinds=set()
    for it in re.split(r', (?=syscall |call )',inits):
        if not it: continue
        if it.startswith('syscall'):
            sym=it.split()[1]
            kinds.add('syscall:'+sym+(':NONCONST' if 'NONCONST' in it else ''))
        else:
            st=re.search(r'calleeStoresViaParam=(\w+)',it)
            kinds.add('call:storesViaParam='+(st.group(1) if st else '?'))
    if not kinds: none[elf]+=1
    for k in kinds: per[elf][k]+=1; c[k]+=1
print("sites",dict(sites)); print("TOTAL",dict(c)); print("no-initialiser-found",dict(none))
for e,v in per.items(): print(e,dict(v))
