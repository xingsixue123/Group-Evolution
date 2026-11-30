import sys
PR, WS = sys.argv[1], sys.argv[2]
a = open(PR+'/Pool/P0292/Assembly.lean').read().split('\n')
b = open(PR+'/Pool/P0278/Family.lean').read().split('\n')
fam_body = a[334:421]
assert fam_body[0].strip().startswith('have hT1'), fam_body[0]
assert a[420].strip() == 'linarith', a[420]
fam = '\n'.join(fam_body)
old = "  refine ⟨machF n T q A, machF_hom n T q A, ?_, q / 2, by positivity, by linarith, ?_⟩"
assert fam.count(old) == 1
fam = fam.replace(old, "  refine ⟨machF_hom n T q A, ?_, q / 2, by positivity, by linarith, ?_⟩")
st_body = b[88:147]
assert st_body[0].strip().startswith('have hT'), st_body[0]
assert b[146].strip() == 'linarith', b[146]
st = '\n'.join(st_body)
old2 = """  obtain ⟨M, hM, hmem, γ, h0, h1, β, Tb, hγ, hγT, hTb, hβ0, hβ, hreg⟩ :=
    hF n T hn hnT hq A hA"""
assert st.count(old2) == 1
st = st.replace(old2, """  obtain ⟨hM, hmem, γ, h0, h1, β, Tb, hγ, hγT, hTb, hβ0, hβ, hreg⟩ :=
    hF n T q hn hnT hq (qOf_le c k n T hn hT) A hA""")
old3 = "  refine ⟨M.toMachine, ⟨M, hM, rfl⟩, toMachine_isHomogeneous hM, ?_, fun ℓ => ?_⟩"
assert st.count(old3) == 1
st = st.replace(old3, "  refine ⟨hM, ?_, fun ℓ => ?_⟩")
tmpl = open(WS+'/../gen/Explicit.tmpl').read()
out = tmpl.replace('%%FAM_BODY%%', fam).replace('%%STEP_BODY%%', st)
open(WS+'/Audit/Explicit.lean','w').write(out)
print('ok', len(fam.split('\n')), len(st.split('\n')))
