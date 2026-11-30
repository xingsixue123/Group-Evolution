import Pool.P0279.ArrAge

/-!
# Tests for `algT_arr_age`

`algT_arr_age` is at least as general as P0266's `algT_arr`: P0266's theorem is recovered from it through P0268's
`hΛ'_of_P0250` (unrestricted margins dominate the age-capped ones), with `Θn` the largest starting thread.
-/

namespace Pool.P0279.Tests

open Pool.P0279

set_option maxHeartbeats 4000000 in
/-- **P0266's `algT_arr` follows from `algT_arr_age`** (same statement, checked with `type_of%`). -/
theorem algT_arr_recovered : type_of% @Pool.P0266.algT_arr := by
  intro n ι _ _ P η L N G γ wE ρG ℓ T rc0 hD hL hN hη δ hδ hρG hγ hwE0 hwE hTL hcB0 Ls Lb Lc Lt κ xmin M ρ nn TT Θ
    hLs hLb hLc hLt hκ hxm hxm1 hxr hn hTT hM hρ0 hBt0 hρ hx0 hx hΘ hlay hθ hR1 hBt hT cstar hE hthr i harm hΛ' hTΘ
    h1 hlayOK hxr0 hxr1 hcw hLs0 hLb0 hκ1 Ld Lf hlevT hLv2 hLdf ps q hps0 hps1 hq0 hq1 hEm hBm hTθ M0 kk hM0 hk hp
    s0 δs hs S' hM0S hρS hsl hG1 Mw hMw cz _ hMa hMc
  classical
  exact algT_arr_age P η L N G γ wE ρG ℓ T rc0
    (Finset.univ.sup (Pool.P0225.withAlgG P η L N G γ wE ρG).thr0)
    (fun c => Finset.le_sup (Finset.mem_univ c)) hD hL hN hη hδ hρG hγ hwE0 hwE hTL hcB0 hLs hLb hLc hLt hκ hxm
    hxm1 hxr hn hTT hM hρ0 hBt0 hρ hx0 hx hΘ hlay hθ hR1 hBt hT cstar hE hthr i harm
    (Pool.P0268.hΛ'_of_P0250 P η L N G γ wE ρG T _ hcB0 hLb hLs hM hΛ') hTΘ h1 hlayOK hxr0 hxr1 hcw hLs0 hLb0 hκ1
    hlevT hLv2 hLdf hps0 hps1 hq0 hq1 hEm hBm hTθ M0 kk hM0 hk hp s0 δs hs S' hM0S hρS hsl hG1 Mw hMw cz hMa hMc

end Pool.P0279.Tests
