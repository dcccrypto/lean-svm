p='LeanSVM/Verify/OfferCallExample.lean'
s=open(p).read()
i=s.index('def reads : Reads'); j=s.index('specs := [', i)+len('specs := [')
s=s[:j]+'(4, { signer := true }), '+s[j:]
out=[l for l in s.split('\n') if 'Query.signer 4' not in l]
open(p,'w').write('\n'.join(out))
