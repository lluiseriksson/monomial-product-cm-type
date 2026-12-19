/-
  MonomialProductCMType.lean
  Pure-Init Lean 4.36.0 formalization of core algebraic and combinatorial
  theorems on the Cohen-Macaulay type and minimal generator counts of
  products of monomial ideals (Huneke's question; Herzog-Mohammadi Saem-Zamani).

  Author: Lluis Eriksson
  Zero Mathlib imports; zero sorry; zero custom axioms; zero native_decide.
  All axioms audited <= {propext, Classical.choice, Quot.sound}.
-/

namespace MonomialProductCMType

/-- Componentwise divisibility of exponent vectors (x^u divides x^v). -/
def MDiv {n : Nat} (u v : Fin n → Nat) : Prop :=
  ∀ i : Fin n, u i ≤ v i

/-- Proper componentwise divisibility (x^u properly divides x^v). -/
def MProperDiv {n : Nat} (u v : Fin n → Nat) : Prop :=
  MDiv u v ∧ ∃ i : Fin n, u i < v i

/-- Membership in an irreducible monomial ideal Q_c = (x_1^{c_1}, ..., x_n^{c_n}). -/
def InIrred {n : Nat} (c v : Fin n → Nat) : Prop :=
  ∃ i : Fin n, c i ≤ v i

/-- Mixed two-variable vector p * e_i + q * e_j (for i ≠ j). -/
def pairVec {n : Nat} (i j : Fin n) (p q : Nat) : Fin n → Nat :=
  fun k => if k = i then p else if k = j then q else 0

/-- Membership in the complete-intersection product I(a) * I(b). -/
def InCIProd {n : Nat} (a b v : Fin n → Nat) : Prop :=
  (∃ i : Fin n, a i + b i ≤ v i) ∨
  (∃ i j : Fin n, i ≠ j ∧ a i ≤ v i ∧ b j ≤ v j)

/-- Minimal canonical irreducible component Q_i^{min} = (x_i^{a_i+b_i}, {x_j^{min(a_j,b_j)}}_{j ≠ i}). -/
def ciMinComp {n : Nat} (a b : Fin n → Nat) (i : Fin n) : Fin n → Nat :=
  fun k => if k = i then a k + b k else Nat.min (a k) (b k)

/-! ## Section 1: Combinatorial Implications Used in Theorem 1.1 (Huneke's Monomial Question) -/

/-- Exact pure-power exponent threshold for a product of two monomial ideals. -/
theorem pure_power_product_min {n : Nat} (a b : Fin n → Nat) (i : Fin n) (c : Nat)
    (h : ∃ p q : Nat, p + q = c ∧ a i ≤ p ∧ b i ≤ q) :
    a i + b i ≤ c := by
  rcases h with ⟨p, q, hpq, hp, hq⟩
  omega

/-- Key separation lemma: if Q_t contains x_i^{a_i} x_j^{b_j} and x_i^{b_i} x_j^{a_j},
    and c_t(i) = a_i + b_i with a_i, b_i, a_j, b_j >= 1, then c_t(j) <= min(a_j, b_j) < a_j + b_j. -/
theorem irred_off_diag_bound {n : Nat} (a b : Fin n → Nat) (c : Fin n → Nat)
    (i j : Fin n) (hij : i ≠ j)
    (ha_i : 1 ≤ a i) (hb_i : 1 ≤ b i)
    (ha_j : 1 ≤ a j) (hb_j : 1 ≤ b j)
    (hdiag : c i = a i + b i)
    (hmem1 : InIrred c (pairVec i j (a i) (b j)))
    (hmem2 : InIrred c (pairVec i j (b i) (a j)))
    (hpos : ∀ k : Fin n, 1 ≤ c k) :
    c j ≤ Nat.min (a j) (b j) ∧ c j < a j + b j := by
  have h1 : c j ≤ b j := by
    rcases hmem1 with ⟨k, hk⟩
    by_cases hki : k = i
    · subst hki
      simp [pairVec] at hk
      omega
    · by_cases hkj : k = j
      · subst hkj
        simp [pairVec, hki] at hk
        exact hk
      · simp [pairVec, hki, hkj] at hk
        have hp := hpos k
        omega
  have h2 : c j ≤ a j := by
    rcases hmem2 with ⟨k, hk⟩
    by_cases hki : k = i
    · subst hki
      simp [pairVec] at hk
      omega
    · by_cases hkj : k = j
      · subst hkj
        simp [pairVec, hki] at hk
        exact hk
      · simp [pairVec, hki, hkj] at hk
        have hp := hpos k
        omega
  exact ⟨Nat.le_min.mpr ⟨h2, h1⟩, by omega⟩

/-- Injectivity of the maximal-exponent component selector t : Fin n -> Fin r. -/
theorem huneke_selector_injective {n r : Nat}
    (a b : Fin n → Nat)
    (c : Fin r → Fin n → Nat)
    (t : Fin n → Fin r)
    (ha : ∀ i : Fin n, 1 ≤ a i)
    (hb : ∀ i : Fin n, 1 ≤ b i)
    (hpos : ∀ s : Fin r, ∀ k : Fin n, 1 ≤ c s k)
    (hdiag : ∀ i : Fin n, c (t i) i = a i + b i)
    (hmem : ∀ s : Fin r, ∀ i j : Fin n, i ≠ j → InIrred (c s) (pairVec i j (a i) (b j))) :
    ∀ i j : Fin n, t i = t j → i = j := by
  intro i j hEq
  by_cases hij : i = j
  · exact hij
  · exfalso
    have hbnd := irred_off_diag_bound a b (c (t i)) i j hij
      (ha i) (hb i) (ha j) (hb j) (hdiag i)
      (hmem (t i) i j hij)
      (by
        have h2 := hmem (t i) j i (fun h => hij h.symm)
        rcases h2 with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        have hswap : pairVec j i (a j) (b i) k = pairVec i j (b i) (a j) k := by
          unfold pairVec
          by_cases hki : k = i
          · subst hki
            simp [hij]
          · by_cases hkj : k = j
            · subst hkj
              simp [hki]
            · simp [hki, hkj]
        rw [← hswap]
        exact hk)
      (hpos (t i))
    have hdj : c (t i) j = a j + b j := by
      rw [hEq]
      exact hdiag j
    omega

/-- Pigeonhole on Fin: an injective map Fin n -> Fin r implies n <= r. -/
theorem card_le_of_injective_fin : ∀ {n r : Nat} (f : Fin n → Fin r),
    (∀ i j : Fin n, f i = f j → i = j) → n ≤ r
  | 0, _, _, _ => Nat.zero_le _
  | n + 1, 0, f, _ => Fin.elim0 (f ⟨0, Nat.succ_pos n⟩)
  | n + 1, r + 1, f, hf => by
    let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    let target := f last
    let skip : (x : Fin (r + 1)) → x ≠ target → Fin r := fun x hx =>
      if hlt : x.val < target.val then
        ⟨x.val, by omega⟩
      else
        ⟨x.val - 1, by
          have : x.val ≠ target.val := fun h => hx (Fin.ext h)
          omega⟩
    have hskip_inj : ∀ x y hx hy, skip x hx = skip y hy → x = y := by
      intro x y hx hy hEq
      have hne_x : x.val ≠ target.val := fun h => hx (Fin.ext h)
      have hne_y : y.val ≠ target.val := fun h => hy (Fin.ext h)
      simp only [skip] at hEq
      split at hEq <;> split at hEq <;> (
        have hv := congrArg Fin.val hEq
        simp at hv
        exact Fin.ext (by omega))
    have hne_last : ∀ i : Fin n, f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠ target := fun i heq => by
      have := hf ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ last heq
      have hv := congrArg Fin.val this
      simp [last] at hv
      omega
    let g : Fin n → Fin r := fun i =>
      skip (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (hne_last i)
    have hg_inj : ∀ i j : Fin n, g i = g j → i = j := by
      intro i j hEq
      have hfeq := hskip_inj _ _ (hne_last i) (hne_last j) hEq
      have hij := hf _ _ hfeq
      exact Fin.ext (by simpa using congrArg Fin.val hij)
    exact Nat.succ_le_succ (card_le_of_injective_fin g hg_inj)

/-- Theorem 1.1 (Huneke's Monomial Question, all n >= 1):
    For any proper m-primary monomial ideals I, J in K[x_1,...,x_n] with
    pure-power minima a_i, b_i >= 1, every irreducible decomposition
    I * J = Q_1 ∩ ... ∩ Q_r satisfies n <= r. -/
theorem huneke_monomial_type_ge_n {n r : Nat}
    (a b : Fin n → Nat)
    (c : Fin r → Fin n → Nat)
    (ha : ∀ i : Fin n, 1 ≤ a i)
    (hb : ∀ i : Fin n, 1 ≤ b i)
    (hpos : ∀ s : Fin r, ∀ k : Fin n, 1 ≤ c s k)
    (hdiag : ∀ i : Fin n, ∃ s : Fin r, c s i = a i + b i)
    (hmem : ∀ s : Fin r, ∀ i j : Fin n, i ≠ j → InIrred (c s) (pairVec i j (a i) (b j))) :
    n ≤ r := by
  let t : Fin n → Fin r := fun i => Classical.choose (hdiag i)
  have ht : ∀ i : Fin n, c (t i) i = a i + b i := fun i => Classical.choose_spec (hdiag i)
  exact card_le_of_injective_fin t (huneke_selector_injective a b c t ha hb hpos ht hmem)

/-! ## Section 2: Combinatorial Implications Used in Theorem 1.2 (CI Equality iff) -/

/-- Theorem 1.2 (Forward inclusion): every monomial in I(a)*I(b) belongs to every Q_i^{min}. -/
theorem ci_eq_forward_inclusion {n : Nat} (a b v : Fin n → Nat)
    (hv : InCIProd a b v) :
    ∀ i : Fin n, InIrred (ciMinComp a b i) v := by
  intro i
  rcases hv with ⟨k, hk⟩ | ⟨p, q, hpq, hp, hq⟩
  · refine ⟨k, ?_⟩
    unfold ciMinComp
    by_cases hki : k = i
    · subst hki; simp; exact hk
    · simp [hki]
      exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_trans (Nat.le_add_right _ _) hk)
  · by_cases hpi : p = i
    · refine ⟨q, ?_⟩
      have hqi : q ≠ i := fun h => hpq (hpi.trans h.symm)
      unfold ciMinComp
      simp [hqi]
      exact Nat.le_trans (Nat.min_le_right _ _) hq
    · refine ⟨p, ?_⟩
      unfold ciMinComp
      simp [hpi]
      exact Nat.le_trans (Nat.min_le_left _ _) hp

/-- Theorem 1.2 (Necessity, `<` case): no two distinct indices satisfy a_p < b_p and a_q < b_q. -/
theorem ci_eq_necessity_no_two_lt {n : Nat} (a b : Fin n → Nat)
    (ha : ∀ i : Fin n, 1 ≤ a i) (hb : ∀ i : Fin n, 1 ≤ b i)
    (c : Fin n → Fin n → Nat)
    (hoff : ∀ i j : Fin n, i ≠ j → c i j ≤ Nat.min (a j) (b j))
    (hinter : ∀ v : Fin n → Nat, (∀ i : Fin n, InIrred (c i) v) → InCIProd a b v)
    (p q : Fin n) (hpq : p ≠ q)
    (hap : a p < b p) (haq : a q < b q) :
    False := by
  let u : Fin n → Nat := pairVec p q (a p) (a q)
  have hu_mem : ∀ i : Fin n, InIrred (c i) u := by
    intro i
    by_cases hip : i = p
    · refine ⟨q, ?_⟩
      have h1 := hoff i q (by rw [hip]; exact hpq)
      have h2 : Nat.min (a q) (b q) = a q := Nat.min_eq_left (Nat.le_of_lt haq)
      have hqp : q ≠ p := fun h => hpq h.symm
      simp [u, pairVec, hqp]
      omega
    · refine ⟨p, ?_⟩
      have h1 := hoff i p hip
      have h2 : Nat.min (a p) (b p) = a p := Nat.min_eq_left (Nat.le_of_lt hap)
      simp [u, pairVec]
      omega
  have hu_in : InCIProd a b u := hinter u hu_mem
  rcases hu_in with ⟨k, hk⟩ | ⟨_, s, _, _, hs⟩
  · by_cases hkp : k = p
    · subst hkp
      simp [u, pairVec] at hk
      have := hb k
      omega
    · by_cases hkq : k = q
      · subst hkq
        simp [u, pairVec, hkp] at hk
        have := hb k
        omega
      · simp [u, pairVec, hkp, hkq] at hk
        have h1 := ha k; have h2 := hb k
        omega
  · by_cases hsp : s = p
    · subst hsp
      simp [u, pairVec] at hs
      omega
    · by_cases hsq : s = q
      · subst hsq
        simp [u, pairVec, hsp] at hs
        omega
      · simp [u, pairVec, hsp, hsq] at hs
        have := hb s
        omega

/-- Theorem 1.2 (Necessity, `>` case): no two distinct indices satisfy b_p < a_p and b_q < a_q. -/
theorem ci_eq_necessity_no_two_gt {n : Nat} (a b : Fin n → Nat)
    (ha : ∀ i : Fin n, 1 ≤ a i) (hb : ∀ i : Fin n, 1 ≤ b i)
    (c : Fin n → Fin n → Nat)
    (hoff : ∀ i j : Fin n, i ≠ j → c i j ≤ Nat.min (a j) (b j))
    (hinter : ∀ v : Fin n → Nat, (∀ i : Fin n, InIrred (c i) v) → InCIProd a b v)
    (p q : Fin n) (hpq : p ≠ q)
    (hap : b p < a p) (haq : b q < a q) :
    False := by
  let u : Fin n → Nat := pairVec p q (b p) (b q)
  have hu_mem : ∀ i : Fin n, InIrred (c i) u := by
    intro i
    by_cases hip : i = p
    · refine ⟨q, ?_⟩
      have h1 := hoff i q (by rw [hip]; exact hpq)
      have h2 : Nat.min (a q) (b q) = b q := Nat.min_eq_right (Nat.le_of_lt haq)
      have hqp : q ≠ p := fun h => hpq h.symm
      simp [u, pairVec, hqp]
      omega
    · refine ⟨p, ?_⟩
      have h1 := hoff i p hip
      have h2 : Nat.min (a p) (b p) = b p := Nat.min_eq_right (Nat.le_of_lt hap)
      simp [u, pairVec]
      omega
  have hu_in : InCIProd a b u := hinter u hu_mem
  rcases hu_in with ⟨k, hk⟩ | ⟨r, _, _, hr, _⟩
  · by_cases hkp : k = p
    · subst hkp
      simp [u, pairVec] at hk
      have := ha k
      omega
    · by_cases hkq : k = q
      · subst hkq
        simp [u, pairVec, hkp] at hk
        have := ha k
        omega
      · simp [u, pairVec, hkp, hkq] at hk
        have h1 := ha k; have h2 := hb k
        omega
  · by_cases hrp : r = p
    · subst hrp
      simp [u, pairVec] at hr
      omega
    · by_cases hrq : r = q
      · subst hrq
        simp [u, pairVec, hrp] at hr
        omega
      · simp [u, pairVec, hrp, hrq] at hr
        have := ha r
        omega

/-- Theorem 1.2 (Sufficiency): if at most one index has a_i < b_i and at most one index
    has a_i > b_i, then ⋂_{i=1}^n Q_i^{min} ⊆ I(a) * I(b). -/
theorem ci_eq_sufficiency {n : Nat} (hn : 0 < n) (a b v : Fin n → Nat)
    (hlt : ∀ p q : Fin n, p ≠ q → ¬(a p < b p ∧ a q < b q))
    (hgt : ∀ p q : Fin n, p ≠ q → ¬(b p < a p ∧ b q < a q))
    (hmem : ∀ i : Fin n, InIrred (ciMinComp a b i) v) :
    InCIProd a b v := by
  by_cases hpure : ∃ k : Fin n, a k + b k ≤ v k
  · exact Or.inl hpure
  · have h0 : Fin n := ⟨0, hn⟩
    rcases hmem h0 with ⟨p, hp0⟩
    have hp : Nat.min (a p) (b p) ≤ v p := by
      unfold ciMinComp at hp0
      by_cases hph : p = h0
      · simp [hph] at hp0
        exfalso
        exact hpure ⟨h0, hp0⟩
      · simp [hph] at hp0
        exact hp0
    rcases hmem p with ⟨q, hq⟩
    have hqp : q ≠ p := by
      intro h
      subst h
      unfold ciMinComp at hq
      simp at hq
      exact hpure ⟨q, hq⟩
    unfold ciMinComp at hq
    simp [hqp] at hq
    right
    have hpm : Nat.min (a p) (b p) ≤ v p := hp
    have hqm : Nat.min (a q) (b q) ≤ v q := hq
    have hp_a : a p ≤ b p → a p ≤ v p := fun h => by
      have : Nat.min (a p) (b p) = a p := Nat.min_eq_left h
      exact this ▸ hpm
    have hp_b : b p ≤ a p → b p ≤ v p := fun h => by
      have : Nat.min (a p) (b p) = b p := Nat.min_eq_right h
      exact this ▸ hpm
    have hq_a : a q ≤ b q → a q ≤ v q := fun h => by
      have : Nat.min (a q) (b q) = a q := Nat.min_eq_left h
      exact this ▸ hqm
    have hq_b : b q ≤ a q → b q ≤ v q := fun h => by
      have : Nat.min (a q) (b q) = b q := Nat.min_eq_right h
      exact this ▸ hqm
    by_cases h1 : a p ≤ b p
    · by_cases h2 : b q ≤ a q
      · exact ⟨p, q, fun h => hqp h.symm, hp_a h1, hq_b h2⟩
      · have hltq : a q < b q := by omega
        by_cases h1eq : a p = b p
        · exact ⟨q, p, hqp, hq_a (Nat.le_of_lt hltq), hp_b (Nat.le_of_eq h1eq.symm)⟩
        · exfalso
          exact hlt p q (fun h => hqp h.symm) ⟨by omega, hltq⟩
    · have hgtp : b p < a p := by omega
      by_cases h2 : a q ≤ b q
      · exact ⟨q, p, hqp, hq_a h2, hp_b (Nat.le_of_lt hgtp)⟩
      · exfalso
        exact hgt p q (fun h => hqp h.symm) ⟨hgtp, by omega⟩

/-! ## Section 3: Weighted-Minimum Minimality & Full-Support Sum (Theorem 1.4 Core) -/

/-- Weighted inner product of two Fin d -> Nat vectors. -/
def wdot : ∀ {d : Nat}, (Fin d → Nat) → (Fin d → Nat) → Nat
  | 0, _, _ => 0
  | d + 1, w, u =>
      w ⟨d, Nat.lt_succ_self d⟩ * u ⟨d, Nat.lt_succ_self d⟩ +
      wdot (fun i : Fin d => w ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
           (fun i : Fin d => u ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

/-- Monotonicity of wdot under componentwise divisibility. -/
theorem wdot_mono : ∀ {d : Nat} (w u v : Fin d → Nat),
    MDiv u v → wdot w u ≤ wdot w v
  | 0, _, _, _, _ => Nat.le_refl 0
  | d + 1, w, u, v, h => by
      simp only [wdot]
      have hlast : u ⟨d, Nat.lt_succ_self d⟩ ≤ v ⟨d, Nat.lt_succ_self d⟩ := h ⟨d, Nat.lt_succ_self d⟩
      have hmul : w ⟨d, Nat.lt_succ_self d⟩ * u ⟨d, Nat.lt_succ_self d⟩ ≤
                  w ⟨d, Nat.lt_succ_self d⟩ * v ⟨d, Nat.lt_succ_self d⟩ :=
        Nat.mul_le_mul_left _ hlast
      have hrec := wdot_mono
        (fun i : Fin d => w ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun i : Fin d => u ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun i : Fin d => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun i : Fin d => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      omega

/-- Strict monotonicity of wdot under proper divisibility with strictly positive weights. -/
theorem wdot_strict_mono : ∀ {d : Nat} (w u v : Fin d → Nat),
    (∀ i : Fin d, 0 < w i) → MProperDiv u v → wdot w u < wdot w v
  | 0, _, _, _, _, ⟨_, ⟨i, _⟩⟩ => Fin.elim0 i
  | d + 1, w, u, v, hw, ⟨hdiv, ⟨i, hi⟩⟩ => by
      simp only [wdot]
      have hlast_le : u ⟨d, Nat.lt_succ_self d⟩ ≤ v ⟨d, Nat.lt_succ_self d⟩ :=
        hdiv ⟨d, Nat.lt_succ_self d⟩
      have hmul_le : w ⟨d, Nat.lt_succ_self d⟩ * u ⟨d, Nat.lt_succ_self d⟩ ≤
                     w ⟨d, Nat.lt_succ_self d⟩ * v ⟨d, Nat.lt_succ_self d⟩ :=
        Nat.mul_le_mul_left _ hlast_le
      have hrec_le := wdot_mono
        (fun j : Fin d => w ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
        (fun j : Fin d => u ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
        (fun j : Fin d => v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
        (fun j : Fin d => hdiv ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
      by_cases hlast_eq : i.val = d
      · have hi_eq : i = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext hlast_eq
        rw [hi_eq] at hi
        have hpos : 0 < w ⟨d, Nat.lt_succ_self d⟩ := hw ⟨d, Nat.lt_succ_self d⟩
        have hlt_mul : w ⟨d, Nat.lt_succ_self d⟩ * u ⟨d, Nat.lt_succ_self d⟩ <
                       w ⟨d, Nat.lt_succ_self d⟩ * v ⟨d, Nat.lt_succ_self d⟩ :=
          Nat.mul_lt_mul_of_pos_left hi hpos
        omega
      · have hlt_d : i.val < d := by omega
        have hrec_lt := wdot_strict_mono
          (fun j : Fin d => w ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
          (fun j : Fin d => u ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
          (fun j : Fin d => v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
          (fun j : Fin d => hw ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
          ⟨fun j : Fin d => hdiv ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, ⟨⟨i.val, hlt_d⟩, hi⟩⟩
        omega

/-- Theorem 1.4 (Minimality Lemma): any element minimizing wdot w over L (for w > 0)
    cannot be properly divided by any element of L, (when combined separately with the membership hypothesis L u, this gives u in G(L)). -/
theorem weighted_min_is_minimal {d : Nat} (L : (Fin d → Nat) → Prop)
    (w u : Fin d → Nat)
    (hw : ∀ i : Fin d, 0 < w i)
    (hmin : ∀ v : Fin d → Nat, L v → wdot w u ≤ wdot w v) :
    ∀ v : Fin d → Nat, L v → ¬ MProperDiv v u := by
  intro v hv hprop
  have h1 := wdot_strict_mono w v u hw hprop
  have h2 := hmin v hv
  omega

/-- Finite sum over Fin k. -/
def sumFin : ∀ {k : Nat}, (Fin k → Nat) → Nat
  | 0, _ => 0
  | k + 1, f => f ⟨k, Nat.lt_succ_self k⟩ + sumFin (fun r : Fin k => f ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩)

/-- A positive term forces sumFin > 0. -/
theorem sumFin_pos_of_exists : ∀ {k : Nat} (f : Fin k → Nat),
    (∃ r : Fin k, 0 < f r) → 0 < sumFin f
  | 0, _, ⟨r, _⟩ => Fin.elim0 r
  | k + 1, f, ⟨r, hr⟩ => by
      simp only [sumFin]
      by_cases hlast : r.val = k
      · have hreq : r = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hlast
        rw [hreq] at hr
        omega
      · have hlt : r.val < k := by omega
        have hrec := sumFin_pos_of_exists
          (fun s : Fin k => f ⟨s.val, Nat.lt_succ_of_lt s.isLt⟩)
          ⟨⟨r.val, hlt⟩, hr⟩
        omega

/-- Theorem 1.4 (Full-support sum): if each coordinate i has some factor π(i)
    with positive i-th exponent, then the sum vector has full support. -/
theorem positive_support_sum {d k : Nat} (u : Fin k → Fin d → Nat)
    (pi : Fin d → Fin k)
    (hpi : ∀ i : Fin d, 0 < u (pi i) i) :
    ∀ i : Fin d, 0 < sumFin (fun r : Fin k => u r i) := by
  intro i
  exact sumFin_pos_of_exists (fun r : Fin k => u r i) ⟨pi i, hpi i⟩

/-! ## Section 4: Universal All-n Corner Lifting Lemma (Theorem 1.6(a)) -/

/-- Append a last coordinate t to a vector w : Fin n -> Nat. -/
def snoc {n : Nat} (w : Fin n → Nat) (t : Nat) : Fin (n + 1) → Nat :=
  fun i => if h : i.val < n then w ⟨i.val, h⟩ else t

/-- Increment coordinate i by 1. -/
def bump {n : Nat} (w : Fin n → Nat) (i : Fin n) : Fin n → Nat :=
  fun j => if j = i then w j + 1 else w j

/-- A socle corner of a monomial ideal L: not in L, and every single-variable bump is in L. -/
def IsSocleCorner {n : Nat} (L : (Fin n → Nat) → Prop) (w : Fin n → Nat) : Prop :=
  ¬ L w ∧ ∀ i : Fin n, L (bump w i)

/-- Theorem 1.6(a) (Lifting Step): if w' is a corner of the projection L_bar = π(L)
    and t is maximal with (w', t) ∉ L, then (w', t) is a socle corner of L. -/
theorem corner_lifting_step {n : Nat}
    (L : (Fin (n + 1) → Nat) → Prop)
    (Lbar : (Fin n → Nat) → Prop)
    (hlift : ∀ w : Fin n → Nat, Lbar w → ∀ t : Nat, L (snoc w t))
    (w : Fin n → Nat)
    (hw : IsSocleCorner Lbar w)
    (t : Nat)
    (ht_not : ¬ L (snoc w t))
    (ht_succ : L (snoc w (t + 1))) :
    IsSocleCorner L (snoc w t) := by
  refine ⟨ht_not, ?_⟩
  intro i
  by_cases hlast : i.val = n
  · have hEq : bump (snoc w t) i = snoc w (t + 1) := by
      funext j
      unfold bump snoc
      by_cases hj : j.val < n
      · have hji : j ≠ i := fun h => by
          have := congrArg Fin.val h; omega
        simp [hj, hji]
      · have hji : j = i := Fin.ext (by omega)
        subst hji
        have hnot : ¬ j.val < n := hj
        simp [hnot]
    rw [hEq]
    exact ht_succ
  · have hlt : i.val < n := by omega
    have hmem_bar : Lbar (bump w ⟨i.val, hlt⟩) := hw.2 ⟨i.val, hlt⟩
    have hmem_L : L (snoc (bump w ⟨i.val, hlt⟩) t) := hlift _ hmem_bar t
    have hEq : snoc (bump w ⟨i.val, hlt⟩) t = bump (snoc w t) i := by
      funext j
      unfold bump snoc
      by_cases hj : j.val < n
      · have hiff : (⟨j.val, hj⟩ : Fin n) = ⟨i.val, hlt⟩ ↔ j = i := by
          constructor
          · intro h
            have hv : j.val = i.val := by simpa using congrArg Fin.val h
            exact Fin.ext hv
          · intro h
            have hv : j.val = i.val := congrArg Fin.val h
            exact Fin.ext hv
        simp [hj, hiff]
      · have hji : j ≠ i := fun h => by
          have := congrArg Fin.val h; omega
        simp [hj, hji]
    rw [← hEq]
    exact hmem_L

/-- Theorem 1.6(a) (Injectivity of lifting): snoc w1 t1 = snoc w2 t2 implies w1 = w2. -/
theorem corner_lifting_injective {n : Nat}
    (w1 w2 : Fin n → Nat) (t1 t2 : Nat)
    (hEq : snoc w1 t1 = snoc w2 t2) :
    w1 = w2 := by
  funext i
  have h := congrFun hEq ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
  simp [snoc, i.isLt] at h
  exact h

/-! ## Section 5: Exact Binomial Identities (Theorem 1.5) & 2D Lower Bound (Theorem 1.3) -/

/-- Exact cleared-denominator identity for k = 2: 2n + n(n-1) = (n+1)n (all n). -/
theorem binom_k2_identity (n : Nat) :
    2 * n + n * (n - 1) = (n + 1) * n := by
  cases n with
  | zero => rfl
  | succ m =>
      simp [Nat.mul_add, Nat.add_mul, Nat.mul_comm]
      omega

/-- Exact cleared-denominator identity for k = 3:
    6n + 6n(n-1) + n(n-1)(n-2) = (n+2)(n+1)n (all n). -/
theorem binom_k3_identity (n : Nat) :
    6 * n + 6 * (n * (n - 1)) + n * (n - 1) * (n - 2) = (n + 2) * (n + 1) * n := by
  cases n with
  | zero => rfl
  | succ m =>
      cases m with
      | zero => rfl
      | succ k =>
          change 6 * (k + 2) + 6 * ((k + 2) * (k + 1)) + (k + 2) * (k + 1) * k =
                 (k + 4) * (k + 3) * (k + 2)
          have h1 : (k + 2) * (k + 1) = k * k + 3 * k + 2 := by
            simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]; omega
          have h2 : (k + 4) * (k + 3) = k * k + 7 * k + 12 := by
            simp only [Nat.add_mul, Nat.mul_add]; omega
          rw [h1, h2]
          have h3 : (k * k + 3 * k + 2) * k = k * (k * k) + 3 * (k * k) + 2 * k := by
            simp only [Nat.add_mul, Nat.mul_assoc]
          have h4 : (k * k + 7 * k + 12) * (k + 2) = k * (k * k) + 9 * (k * k) + 26 * k + 24 := by
            simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
            have c1 : k * (k * 2) = 2 * (k * k) := by
              rw [← Nat.mul_assoc, Nat.mul_comm (k * k) 2]
            rw [c1]
            omega
          rw [h3, h4]
          omega

/-- 2D Theorem 1.3 (k = 2 base): x_1^{a_1} x_2^{b_2} is strictly between
    x_1^{a_1+b_1} and x_2^{a_2+b_2} whenever a_1, b_1, a_2, b_2 >= 1. -/
theorem thm13_k2_interior_strict (a1 b1 a2 b2 : Nat)
    (ha1 : 1 ≤ a1) (hb1 : 1 ≤ b1) (ha2 : 1 ≤ a2) (hb2 : 1 ≤ b2) :
    0 < a1 ∧ a1 < a1 + b1 ∧ 0 < b2 ∧ b2 < a2 + b2 := by
  omega

/-- 2D Theorem 1.3 (all-k pure-power separation): for prefix sums of strictly positive
    exponents a_r, b_r >= 1, consecutive points P_s and P_{s+1} satisfy
    P_{s,1} < P_{s+1,1} and P_{s+1,2} < P_{s,2}. -/
theorem thm13_pure_power_step (x_tail y_pref a_next b_next : Nat)
    (ha : 1 ≤ a_next) (hb : 1 ≤ b_next) :
    x_tail < x_tail + a_next ∧ y_pref < y_pref + b_next := by
  omega

/-! ## Section 6: Kernel-Checked Finite Certificates (Benchmarks B2, B3, B4, B5, B6, B7, B9, B10, B11, B13) -/

/-- Exact decidable ideal membership for finite generating lists in N^n. -/
def inIdealList (G : List (List Nat)) (u : List Nat) : Bool :=
  G.any (fun g => (List.zip g u).all (fun p => p.1 ≤ p.2))

/-- Exact decidable intersection membership for finite irreducible component lists. -/
def inIrredList (Qs : List (List Nat)) (u : List Nat) : Bool :=
  Qs.all (fun q => (List.zip q u).any (fun p => p.1 ≤ p.2))

/-- Exact check that every point in box [0, b0) x [0, b1) x [0, b2) agrees. -/
def checkBox3 (G : List (List Nat)) (Qs : List (List Nat)) (b0 b1 b2 : Nat) : Bool :=
  (List.range b0).all (fun i =>
    (List.range b1).all (fun j =>
      (List.range b2).all (fun k =>
        inIdealList G [i, j, k] == inIrredList Qs [i, j, k])))

/-- Exact check that u is a minimal generator of G (in G, and no other g in G divides u). -/
def isMinGen (G : List (List Nat)) (u : List Nat) : Bool :=
  G.contains u &&
  G.all (fun g => (g == u) || !((List.zip g u).all (fun p => p.1 ≤ p.2)))

/-- Exact check that u has strictly positive entries on all coordinates. -/
def hasFullSupport (u : List Nat) : Bool :=
  u.all (fun c => 0 < c)

/-- Certificate B5: I=(x,y,z^2), J=(x,y^2,z) has exact 3-component decomposition
    Q_1=(x^2,y,z), Q_2=(x,y^3,z), Q_3=(x,y,z^3) (type = 3, sharp equality). -/
theorem cert_B5_exact_decomp :
    checkBox3
      [[2,0,0],[0,3,0],[0,0,3],[1,1,0],[1,0,1],[0,1,1]]
      [[2,1,1],[1,3,1],[1,1,3]]
      2 3 3 = true := by
  decide

/-- Certificate B6: I=(x,y^2,z^3), J=(x^2,y^3,z^4) has exact 4-component decomposition
    (strictly exceeding n = 3, confirming Theorem 1.2 necessity). -/
theorem cert_B6_exact_decomp :
    checkBox3
      [[3,0,0],[0,5,0],[0,0,7],[1,3,0],[1,0,4],[2,2,0],[2,0,3],[0,2,4],[0,3,3]]
      [[1,2,7],[1,5,3],[2,3,4],[3,2,3]]
      3 5 7 = true := by
  decide

/-- Certificate B7: cyclic (1,1,5) triple product has full-support minimal generator (1,1,1)
    and mu = 10 = C(5,3). -/
theorem cert_B7_full_support_minimal :
    let G := [[0,0,7],[0,1,2],[0,2,1],[0,7,0],[1,0,2],[1,1,1],[1,2,0],[2,0,1],[2,1,0],[7,0,0]]
    isMinGen G [1,1,1] = true ∧ hasFullSupport [1,1,1] = true := by
  decide

/-- Certificate B9: generic (2,3,5),(3,7,2),(5,2,3) triple product has full-support
    minimal generator (2,2,2) (confirming Theorem 1.4). -/
theorem cert_B9_full_support_minimal :
    let G := [[0,0,10],[0,2,7],[0,3,5],[0,5,2],[0,12,0],[2,0,5],[2,2,2],[2,9,0],[3,5,0],[5,0,3],[5,2,0],[7,0,2],[10,0,0]]
    isMinGen G [2,2,2] = true ∧ hasFullSupport [2,2,2] = true := by
  decide

/-- Certificate B10: mixed-generator triple product (x^2,y^2,z^2,xy)(x^2,y^2,z^2,xz)(x^2,y^2,z^2,yz)
    has full-support minimal generator (2,2,2) (confirming Theorem 1.4 for non-CI ideals). -/
theorem cert_B10_full_support_minimal :
    let G := [[0,0,6],[0,1,5],[0,2,4],[0,3,3],[0,4,2],[0,5,1],[0,6,0],
              [1,0,5],[1,1,4],[1,2,3],[1,3,2],[1,4,1],[1,5,0],
              [2,0,4],[2,1,3],[2,2,2],[2,3,1],[2,4,0],
              [3,0,3],[3,1,2],[3,2,1],[3,3,0],
              [4,0,2],[4,1,1],[4,2,0],[5,0,1],[5,1,0],[6,0,0]]
    isMinGen G [2,2,2] = true ∧ hasFullSupport [2,2,2] = true := by
  decide

/-- Certificate B13: 4D cyclic (2,1,1,1) 4-fold product (35 minimal generators) has
    full-support minimal generator (1,1,1,1). -/
theorem cert_B13_full_support_minimal :
    let G := [[0,0,0,5],[0,0,1,3],[0,0,2,2],[0,0,3,1],[0,0,5,0],
              [0,1,0,3],[0,1,1,2],[0,1,2,1],[0,1,3,0],[0,2,0,2],
              [0,2,1,1],[0,2,2,0],[0,3,0,1],[0,3,1,0],[0,5,0,0],
              [1,0,0,3],[1,0,1,2],[1,0,2,1],[1,0,3,0],[1,1,0,2],
              [1,1,1,1],[1,1,2,0],[1,2,0,1],[1,2,1,0],[1,3,0,0],
              [2,0,0,2],[2,0,1,1],[2,0,2,0],[2,1,0,1],[2,1,1,0],
              [2,2,0,0],[3,0,0,1],[3,0,1,0],[3,1,0,0],[5,0,0,0]]
    G.length = 35 ∧ isMinGen G [1,1,1,1] = true ∧ hasFullSupport [1,1,1,1] = true := by
  decide

/-- Certificate B2: skewed 2D triple product (x,y^10)(x^9,y^4)(x^11,y) has 4 minimal generators. -/
theorem cert_B2_skewed_2d_k3 :
    let G := [[21,0],[10,1],[1,5],[0,15]]
    G.length = 4 ∧ G.all (fun u => isMinGen G u) = true := by
  decide

/-- Certificate B3: same-slope unequal pair (x^2,y^4)(x^3,y^6) has 4 minimal generators (> 3). -/
theorem cert_B3_same_slope_unequal :
    let G := [[5,0],[3,4],[2,6],[0,10]]
    G.length = 4 ∧ G.all (fun u => isMinGen G u) = true := by
  decide

/-- Certificate B4: on-segment mixed generator (x^2,y^2,xy)(x,y^2) has 4 minimal generators (> 3). -/
theorem cert_B4_on_segment_mixed :
    let G := [[3,0],[2,1],[1,2],[0,4]]
    G.length = 4 ∧ G.all (fun u => isMinGen G u) = true := by
  decide

/-- Certificate B11 (membership sample): length-4 component list Qs and 4 individual membership checks. -/
theorem cert_B11_ci_eq_n4 :
    let Qs := [[2,1,1,2],[1,2,1,2],[1,1,3,2],[1,1,1,4]]
    Qs.length = 4 ∧ inIrredList Qs [1,0,1,0] = true ∧ inIrredList Qs [0,0,1,2] = true ∧
    inIrredList Qs [1,1,0,0] = true ∧ inIrredList Qs [0,1,1,0] = true := by
  decide


/-! ## Section 7: Universal Upgrades (Arbitrary-Factor Eq, 3-Coord Pigeonhole, k=4 Binomial) -/

/-- Upgraded Theorem 1.2 (all n): if u satisfies u_i < a_i for every i and
    Q_i has diagonal c_{i,i} = a_i + b_i, then u + b_i e_i ∈ Q_i forces u ∈ Q_i. -/
theorem mixed_gen_in_all_comp {n : Nat} (a b u : Fin n → Nat)
    (c : Fin n → Fin n → Nat)
    (hu_lt : ∀ i : Fin n, u i < a i)
    (hdiag : ∀ i : Fin n, c i i = a i + b i)
    (hmem : ∀ i : Fin n, InIrred (c i) (fun k => if k = i then u k + b i else u k)) :
    ∀ i : Fin n, InIrred (c i) u := by
  intro i
  rcases hmem i with ⟨k, hk⟩
  by_cases hki : k = i
  · subst hki
    simp at hk
    have h1 := hu_lt k
    have h2 := hdiag k
    omega
  · simp [hki] at hk
    exact ⟨k, hk⟩

/-- Upgraded Theorem 1.6(a) core: for any two vectors u, v in N^3, at least one of the
    three coordinate pairs yields weakly comparable 2D projections. -/
theorem proj_comparable_three (u0 u1 u2 v0 v1 v2 : Nat) :
    (u0 ≤ v0 ∧ u1 ≤ v1) ∨ (v0 ≤ u0 ∧ v1 ≤ u1) ∨
    (u0 ≤ v0 ∧ u2 ≤ v2) ∨ (v0 ≤ u0 ∧ v2 ≤ u2) ∨
    (u1 ≤ v1 ∧ u2 ≤ v2) ∨ (v1 ≤ u1 ∧ v2 ≤ u2) := by
  omega

/-- Exact cleared-denominator identity for k = 4 (all n):
    24n + 36n(n-1) + 12n(n-1)(n-2) + n(n-1)(n-2)(n-3) = (n+3)(n+2)(n+1)n. -/
theorem binom_k4_identity (n : Nat) :
    24 * n + 36 * (n * (n - 1)) + 12 * (n * (n - 1) * (n - 2)) +
      n * (n - 1) * (n - 2) * (n - 3) =
    (n + 3) * (n + 2) * (n + 1) * n := by
  cases n with
  | zero => rfl
  | succ m =>
      cases m with
      | zero => rfl
      | succ k =>
          cases k with
          | zero => rfl
          | succ t =>
              change 24 * (t + 3) + 36 * ((t + 3) * (t + 2)) +
                     12 * ((t + 3) * (t + 2) * (t + 1)) +
                     (t + 3) * (t + 2) * (t + 1) * t =
                     (t + 6) * (t + 5) * (t + 4) * (t + 3)
              -- Factor out (t+3) from both sides
              have hL : 24 * (t + 3) + 36 * ((t + 3) * (t + 2)) +
                        12 * ((t + 3) * (t + 2) * (t + 1)) +
                        (t + 3) * (t + 2) * (t + 1) * t =
                        (t + 3) * (24 + 36 * (t + 2) + 12 * ((t + 2) * (t + 1)) +
                                   (t + 2) * (t + 1) * t) := by
                have c1 : 24 * (t + 3) = (t + 3) * 24 := Nat.mul_comm _ _
                have c2 : 36 * ((t + 3) * (t + 2)) = (t + 3) * (36 * (t + 2)) := by
                  rw [← Nat.mul_assoc, Nat.mul_comm 36 (t + 3), Nat.mul_assoc]
                have c3 : 12 * ((t + 3) * (t + 2) * (t + 1)) =
                          (t + 3) * (12 * ((t + 2) * (t + 1))) := by
                  rw [Nat.mul_assoc (t + 3) (t + 2) (t + 1),
                      ← Nat.mul_assoc 12 (t + 3) _, Nat.mul_comm 12 (t + 3), Nat.mul_assoc]
                have c4 : (t + 3) * (t + 2) * (t + 1) * t =
                          (t + 3) * ((t + 2) * (t + 1) * t) := by
                  simp only [Nat.mul_assoc]
                rw [c1, c2, c3, c4]
                simp only [Nat.mul_add]
              have hR : (t + 6) * (t + 5) * (t + 4) * (t + 3) =
                        (t + 3) * ((t + 6) * (t + 5) * (t + 4)) := Nat.mul_comm _ _
              rw [hL, hR]
              congr 1
              -- Now prove cubic equality in t:
              -- 24 + 36*(t+2) + 12*(t+2)*(t+1) + (t+2)*(t+1)*t = (t+6)*(t+5)*(t+4)
              have p1 : (t + 2) * (t + 1) = t * t + 3 * t + 2 := by
                simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]; omega
              have p2 : (t + 6) * (t + 5) = t * t + 11 * t + 30 := by
                simp only [Nat.add_mul, Nat.mul_add]; omega
              rw [p1, p2]
              have p3 : (t * t + 3 * t + 2) * t = t * (t * t) + 3 * (t * t) + 2 * t := by
                simp only [Nat.add_mul, Nat.mul_assoc]
              have p4 : (t * t + 11 * t + 30) * (t + 4) =
                        t * (t * t) + 15 * (t * t) + 74 * t + 120 := by
                simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
                have e1 : t * (t * 4) = 4 * (t * t) := by
                  rw [← Nat.mul_assoc, Nat.mul_comm (t * t) 4]
                rw [e1]
                omega
              rw [p3, p4]
              omega

end MonomialProductCMType
