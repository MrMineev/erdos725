import Erdos725Proof.Setting

/-!
# Section 6 of the paper: the exact identities

The second part of the formalisation of Section 6 of the paper (`sec:setting`): Lemmas `lem:2`,
`lem:3`, `lem:4`, `lem:5`, `lem:79` and `lem:9`. The table of all statements of Section 6 with
the Lean theorems which prove them, and the dictionary between the paper and
`LatinAsymptotics/Switching/`, are in the module docstring of `Erdos725Proof/Setting.lean`.

Proved here:

* `occ_recursion`, `prob_occ_le`, `abar_ge`: Lemma `lem:2` for the probabilities;
* `sum_link_rule`, `cnt_occ_only`: Lemma `lem:3`(i) for every level `J` (including `J = 0`);
* `overlap_matched_sub`, `link_matched_sub`: Lemmas `lem:4` and `lem:5`(i) for the
  probabilities;
* `link_sym_matched`: the difference of Lemma `lem:79`(ii) with the error event `B₈`;
* `swBad_matched`, `D_matched_free`: the comparison of Lemma `lem:9` with the error event `B₉`.

The remaining statements of these lemmas are theorems of `LatinAsymptotics/Switching/` (see the
table).
-/

open Finset LatinAsymptotics.Switching

namespace Erdos725Proof.Setting

variable {m n : ℕ}

/- ## Lemma `lem:2` -/

/-- **Lemma `lem:2`.** For a column `f` and a symbol `s` free for `J + 1`, and `x = J`,
`a_{J+1} = m/n - ((J+1)/n) · P_J(Link) / ā_J`, where `P_J(Link) = τ_J / 2` (see `cnt_adj`).
The paper's range `1 ≤ J ≤ n - 1` is `J + 1 < n` here; `Ω_{J+1}` must be nonempty. -/
theorem occ_recursion {J : ℕ} (hJ : J + 1 < n) {x f s : Fin n} (hx : x.val = J)
    (hf : J + 1 ≤ f.val) (hs : J + 1 ≤ s.val) (hN : 0 < (Om m n (J + 1)).card) :
    prob (J + 1) (Occ (m := m) f s)
      = (m : ℝ) / n - ((J + 1 : ℕ) : ℝ) / n
          * (prob J (fun R : PRect m n ↦ Link R f x x s) / abar m n J) := by
  subst hx
  have h : n * cnt (m := m) (x.val + 1) (Occ f s)
      + (x.val + 1) * cnt (m := m) x.val (fun R ↦ Link R f x x s)
      = m * (Om m n (x.val + 1)).card := cnt_occ_recursion x.val hJ hf hs
  have h' : (n : ℝ) * cnt (m := m) (x.val + 1) (Occ f s)
      + ((x.val + 1 : ℕ) : ℝ) * cnt (m := m) x.val (fun R ↦ Link R f x x s)
      = m * (Om m n (x.val + 1)).card := by exact_mod_cast h
  have hn : (n : ℝ) ≠ 0 := by
    have : 0 < n := by omega
    positivity
  have hN' : ((Om m n (x.val + 1)).card : ℝ) ≠ 0 := by positivity
  rw [prob_div_abar hN]
  unfold prob
  field_simp
  linarith

/-- **Lemma `lem:2`, `a_J ≤ m/n`.** -/
theorem prob_occ_le {J : ℕ} {f s : Fin n} (hf : J ≤ f.val) (hs : J ≤ s.val) :
    prob J (Occ (m := m) f s) ≤ (m : ℝ) / n := by
  have h := mul_cnt_occ_le (m := m) J hf hs
  have h' : (n : ℝ) * cnt (m := m) J (Occ f s) ≤ m * (Om m n J).card := by exact_mod_cast h
  have hn : (0 : ℝ) < n := by
    have : 0 < n := f.pos
    positivity
  unfold prob
  rcases Nat.eq_zero_or_pos (Om m n J).card with h0 | h0
  · simp only [h0, Nat.cast_zero, div_zero]
    positivity
  · have h0' : (0 : ℝ) < (Om m n J).card := by positivity
    rw [div_le_div_iff₀ h0' hn]
    linarith

/-- **Lemma `lem:2`, `1/ā_J ≤ λ = n/d`**, in the form `d/n ≤ ā_J`. -/
theorem abar_ge {J : ℕ} (hJ : J < n) (h0 : 0 < (Om m n J).card) :
    ((n : ℝ) - m) / n ≤ abar m n J := by
  have h := card_Om_succ_ge (m := m) J hJ
  have hn : (0 : ℝ) < n := by
    have : 0 < n := by omega
    positivity
  have h0' : (0 : ℝ) < (Om m n J).card := by positivity
  unfold abar
  rw [div_le_div_iff₀ hn h0']
  by_cases hm : m ≤ n
  · have h' : ((n - m : ℕ) : ℝ) * (Om m n J).card ≤ n * (Om m n (J + 1)).card := by
      exact_mod_cast h
    rw [Nat.cast_sub hm] at h'
    linarith
  · have h1 : (n : ℝ) - m ≤ 0 := by
      have : (n : ℝ) ≤ m := by exact_mod_cast (not_le.mp hm).le
      linarith
    have h2 := mul_nonpos_of_nonpos_of_nonneg h1 h0'.le
    have h3 : (0 : ℝ) ≤ (Om m n (J + 1)).card * n := by positivity
    linarith

/- ## Lemma `lem:3` -/

/-- **Lemma `lem:3`(i), first equality, for every `J`.** For free columns `c ≠ c'` and free
symbols `s ≠ h`, if `LM` is the common value of `P_J(Link)` to the matched symbols, then
`J · LM + (n - J - 1) · P_J(Link c c' s h) = P_J(U_{cs} ∖ U_{c's})`. In the notation of the
paper (`τ = 2 P(Link)`, `𝔮 = 2 P(U_{cs} ∖ U_{c's})`) this is
`(n - J - 1) τ_J + J τ^M_J = 𝔮_J`. -/
theorem sum_link_rule (J : ℕ) {c c' s h : Fin n} (hc : J ≤ c.val) (hc' : J ≤ c'.val)
    (hs : J ≤ s.val) (hh : J ≤ h.val) (hcc : c ≠ c') (hsh : s ≠ h) (LM : ℕ)
    (hLM : ∀ y : Fin n, y.val < J → cnt (m := m) J (fun R ↦ Link R c c' s y) = LM) :
    J * LM + (n - J - 1) * cnt (m := m) J (fun R ↦ Link R c c' s h)
      = cnt (m := m) J (fun R ↦ Occ c s R ∧ ¬ Occ c' s R) := by
  classical
  have hsum : ∀ g ∈ (univ : Finset (Fin n)),
      cnt (m := m) J (fun R ↦ Link R c c' s g)
        + (if g = s then cnt (m := m) J (fun R ↦ Link R c c' s h) else 0)
      = if g.val < J then LM else cnt (m := m) J (fun R ↦ Link R c c' s h) := by
    intro g _
    split_ifs with h1 h2 h2
    · subst h1; omega
    · subst h1
      rw [Nat.add_eq_right]
      exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun R _ ↦ not_link_self R c c' g)
    · rw [add_zero]
      exact hLM g h2
    · rw [add_zero]
      exact cnt_link_free hc hc' hs (by omega) hc hc' hs hh hcc (fun e ↦ h1 e.symm) hcc hsh
  have h1 := sum_congr rfl hsum
  rw [sum_add_distrib, sum_ite_eq' univ s, if_pos (mem_univ _), sum_cnt_link, sum_ite,
    sum_const, sum_const, smul_eq_mul, smul_eq_mul] at h1
  have hlt : (univ.filter fun g : Fin n ↦ g.val < J).card = J := by
    rw [Fin.card_filter_val_lt]
    have := s.isLt
    omega
  have hge : (univ.filter fun g : Fin n ↦ ¬ g.val < J).card = n - J := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (fun g : Fin n ↦ g.val < J)
    rw [hlt, card_univ, Fintype.card_fin] at this
    omega
  rw [hlt, hge] at h1
  have h2 : n - J = (n - J - 1) + 1 := by
    have := s.isLt
    omega
  rw [h2, add_mul, one_mul] at h1
  linarith

/-- **Lemma `lem:3`(i), second equality.** `P(U_{cs} ∖ U_{c's}) = a_J - P^F_J`, that is
`𝔮_J = 2 (a_J - P^F_J)`. -/
theorem cnt_occ_only (J : ℕ) (c c' s : Fin n) :
    cnt (m := m) J (fun R ↦ Occ c s R ∧ ¬ Occ c' s R)
        + cnt (m := m) J (fun R ↦ Occ c s R ∧ Occ c' s R)
      = cnt (m := m) J (Occ c s) := by
  rw [cnt_split J (Occ (m := m) c s) (Occ c' s), add_comm]

/- ## Lemmas `lem:4` and `lem:5`(i) as probabilities -/

/-- **Lemma `lem:4`.** `P^M_{J+1} - P^F_{J+1} = P_J(U_{cs} ∩ Link) / ā_J`, where
`P_J(U_{cs} ∩ Link) = 𝔲_J / 2`. -/
theorem overlap_matched_sub {J : ℕ} {x c f s : Fin n} (hx : x.val = J) (hc : J + 1 ≤ c.val)
    (hf : J + 1 ≤ f.val) (hs : J + 1 ≤ s.val) (hcf : c ≠ f) :
    prob (m := m) (J + 1) (fun R ↦ Occ c s R ∧ Occ x s R)
        - prob (m := m) (J + 1) (fun R ↦ Occ c s R ∧ Occ f s R)
      = prob (m := m) J (fun R ↦ Occ c s R ∧ Link R f x x s) / abar m n J := by
  subst hx
  have h : cnt (m := m) (x.val + 1) (fun R ↦ Occ c s R ∧ Occ x s R)
      = cnt (m := m) (x.val + 1) (fun R ↦ Occ c s R ∧ Occ f s R)
        + cnt (m := m) x.val (fun R ↦ Occ c s R ∧ Link R f x x s) :=
    cnt_overlap_matched_eq x.val x.isLt hc hf hs hcf
  have h' := prob_succ_sub (D := fun _ ↦ False) (A := fun R ↦ Occ c s R ∧ Occ x s R)
    (B := fun R ↦ Occ c s R ∧ Occ f s R) (C := fun R ↦ Occ c s R ∧ Link R f x x s)
    (by rw [h]; simp [cnt])
  simpa [prob, cnt] using h'

/-- **Lemma `lem:5`(i).** `τ^M_{J+1} - τ_{J+1} = D_J / ā_J` (all three divided by `2`): for
`x = J` and free symbols `s ≠ h`,
`P_{J+1}(Link c c' s x) - P_{J+1}(Link c c' s h)
  = [P_J(Link c c' s x ∩ U_{xh}) - P_J(Link c c' s x ∩ U_{xx})] / ā_J`. -/
theorem link_matched_sub {J : ℕ} {x c c' s h : Fin n} (hx : x.val = J) (hs : J + 1 ≤ s.val)
    (hh : J + 1 ≤ h.val) (hsh : s ≠ h) :
    prob (m := m) (J + 1) (fun R ↦ Link R c c' s x)
        - prob (m := m) (J + 1) (fun R ↦ Link R c c' s h)
      = (prob (m := m) J (fun R ↦ Link R c c' s x ∧ Occ x h R)
          - prob (m := m) J (fun R ↦ Link R c c' s x ∧ Occ x x R)) / abar m n J := by
  subst hx
  exact prob_succ_sub (cnt_link_matched_eq x.val x.isLt hs hh hsh)

/- ## Lemma `lem:79`(ii) -/

/-- The event `B₈` of Lemma `lem:79`(ii): the column `x` is an end of a path of
`Γˢʸᵐ_{x,g}` (the symbols `y = x` and `g = t'`) through `c` or `c'`. -/
def B8 (x g c c' : Fin n) (R : PRect m n) : Prop :=
  TouchPair x g c c' x R ∨ TouchPair g x c c' x R

/-- **Lemma `lem:79`(ii), the difference.** For `x = y = J`, free symbols `s`, `h`, `g` with
`g ∉ {s, h}`, `|𝔳_{J+1} - 𝔳^M_{J+1}| ≤ P_J(E ∩ U_{cy} ∩ B₈) / ā_J`, where `E` is the link
`Link R c c' s h`; stated for the counts, as two inequalities. -/
theorem link_sym_matched {J : ℕ} {x c c' s h g : Fin n} (hx : x.val = J) (hs : J + 1 ≤ s.val)
    (hh : J + 1 ≤ h.val) (hg : J + 1 ≤ g.val) (hgs : g ≠ s) (hgh : g ≠ h) :
    cnt (m := m) (J + 1) (fun R ↦ Link R c c' s h ∧ Occ c g R)
        ≤ cnt (m := m) (J + 1) (fun R ↦ Link R c c' s h ∧ Occ c x R)
          + cnt (m := m) J (fun R ↦ (Link R c c' s h ∧ Occ c x R) ∧ B8 x g c c' R) ∧
    cnt (m := m) (J + 1) (fun R ↦ Link R c c' s h ∧ Occ c x R)
        ≤ cnt (m := m) (J + 1) (fun R ↦ Link R c c' s h ∧ Occ c g R)
          + cnt (m := m) J (fun R ↦ (Link R c c' s h ∧ Occ c x R) ∧ B8 x g c c' R) := by
  have hxg : J ≤ g.val := by omega
  have hsx : s ≠ x := fun e ↦ by rw [e] at hs; omega
  have hhx : h ≠ x := fun e ↦ by rw [e] at hh; omega
  have h0 := free_matched_sym (m := m) hx hg (fun R ↦ Link R c c' s h ∧ Occ c x R)
  have h1 : cnt (m := m) (J + 1)
        (fun R ↦ Link (act 1 (Equiv.swap x g) R) c c' s h ∧ Occ c x (act 1 (Equiv.swap x g) R))
      = cnt (m := m) (J + 1) (fun R ↦ Link R c c' s h ∧ Occ c g R) := by
    refine cnt_congr fun R hR ↦ and_congr ?_ ?_
    · have e := link_act_symbol (mem_Om.mp hR).1 (Equiv.swap x g) c c' s h
      rwa [Equiv.swap_apply_of_ne_of_ne hsx (Ne.symm hgs),
        Equiv.swap_apply_of_ne_of_ne hhx (Ne.symm hgh)] at e
    · simpa using occ_act' 1 (Equiv.swap x g) R c g
  have h2 := switch_error_sym (m := m) hx.ge hxg x (fun R ↦ Link R c c' s h ∧ Occ c x R)
    (fun R ↦ TouchPair x g c c' x R)
    (fun R hR a b hno hZ ↦ link_occ_symSwap hR hx.ge hxg a b hno hZ)
  have h3 := switch_error_sym (m := m) hxg hx.ge x (fun R ↦ Link R c c' s h ∧ Occ c x R)
    (fun R ↦ TouchPair g x c c' x R)
    (fun R hR a b hno hZ ↦ link_occ_symSwap hR hxg hx.ge a b hno hZ)
  have h4 : cnt (m := m) J (fun R ↦ (Link R c c' s h ∧ Occ c x R) ∧ TouchPair x g c c' x R
        ∧ Occ x x R ∧ ¬ Occ x g R)
      ≤ cnt (m := m) J (fun R ↦ (Link R c c' s h ∧ Occ c x R) ∧ B8 x g c c' R) :=
    cnt_le fun R _ hh ↦ ⟨hh.1, Or.inl hh.2.1⟩
  have h5 : cnt (m := m) J (fun R ↦ (Link R c c' s h ∧ Occ c x R) ∧ TouchPair g x c c' x R
        ∧ Occ x g R ∧ ¬ Occ x x R)
      ≤ cnt (m := m) J (fun R ↦ (Link R c c' s h ∧ Occ c x R) ∧ B8 x g c c' R) :=
    cnt_le fun R _ hh ↦ ⟨hh.1, Or.inr hh.2.1⟩
  rw [h1] at h0
  constructor <;> omega

/- ## Lemma `lem:9` -/

/-- The event `B₉` of Lemma `lem:9`: the symbol `y = x` is in exactly one of the columns `x`,
`f`, and its path in `Γ_{x,f}` contains `a` or `b`. -/
def B9 (x f a b : Fin n) (R : PRect m n) : Prop :=
  TouchPair x f a b x (inv R) ∨ TouchPair f x a b x (inv R)

/-- **Lemma `lem:9`, one sign.** For `x = y = K`, a free column `f ∉ {c, c'}` and free
symbols `a`, `b`, `|P_{K+1}(Z⁻(f)) - P_{K+1}(Z⁻(x))| ≤ P_K(Z⁻(x) ∩ B₉) / ā_K`, where
`Z⁻(v) = SwBad c c' s h a b v`; stated for the counts, as two inequalities. -/
theorem swBad_matched {K : ℕ} {x c c' f s h a b : Fin n} (hx : x.val = K)
    (hc : K + 1 ≤ c.val) (hc' : K + 1 ≤ c'.val) (hf : K + 1 ≤ f.val) (hfc : f ≠ c)
    (hfc' : f ≠ c') (ha : K + 1 ≤ a.val) (hb : K + 1 ≤ b.val) :
    cnt (m := m) (K + 1) (SwBad c c' s h a b f)
        ≤ cnt (m := m) (K + 1) (SwBad c c' s h a b x)
          + cnt (m := m) K (fun R ↦ SwBad c c' s h a b x R ∧ B9 x f a b R) ∧
    cnt (m := m) (K + 1) (SwBad c c' s h a b x)
        ≤ cnt (m := m) (K + 1) (SwBad c c' s h a b f)
          + cnt (m := m) K (fun R ↦ SwBad c c' s h a b x R ∧ B9 x f a b R) := by
  have hKf : K ≤ f.val := by omega
  have hKa : K ≤ a.val := by omega
  have hKb : K ≤ b.val := by omega
  have hcx : c ≠ x := fun e ↦ by rw [e] at hc; omega
  have hcx' : c' ≠ x := fun e ↦ by rw [e] at hc'; omega
  have h0 := free_matched_col (m := m) hx hf (SwBad c c' s h a b x)
  have h1 : cnt (m := m) (K + 1) (fun R ↦ SwBad c c' s h a b x (act (Equiv.swap x f) 1 R))
      = cnt (m := m) (K + 1) (SwBad c c' s h a b f) := by
    refine cnt_congr fun R hR ↦ ?_
    have e := swBad_act (Equiv.swap x f) 1 (mem_Om.mp hR).1 c c' s h a b f
    rwa [Equiv.swap_apply_of_ne_of_ne hcx (Ne.symm hfc),
      Equiv.swap_apply_of_ne_of_ne hcx' (Ne.symm hfc'), Equiv.swap_apply_right] at e
  have h2 := switch_error_col (m := m) hx.ge hKf x (SwBad c c' s h a b x)
    (fun R ↦ TouchPair x f a b x (inv R))
    (fun R hR p q hno hZ ↦ (swBad_pathSwap hR (Ne.symm hcx) (Ne.symm hcx') hfc hfc' hx.ge hKf
      hKa hKb x p q hno).mpr hZ)
  have h3 := switch_error_col (m := m) hKf hx.ge x (SwBad c c' s h a b x)
    (fun R ↦ TouchPair f x a b x (inv R))
    (fun R hR p q hno hZ ↦ (swBad_pathSwap hR hfc hfc' (Ne.symm hcx) (Ne.symm hcx') hKf hx.ge
      hKa hKb x p q hno).mpr hZ)
  have h4 : cnt (m := m) K (fun R ↦ SwBad c c' s h a b x R ∧ TouchPair x f a b x (inv R)
        ∧ Occ x x R ∧ ¬ Occ f x R)
      ≤ cnt (m := m) K (fun R ↦ SwBad c c' s h a b x R ∧ B9 x f a b R) :=
    cnt_le fun R _ hh ↦ ⟨hh.1, Or.inl hh.2.1⟩
  have h5 : cnt (m := m) K (fun R ↦ SwBad c c' s h a b x R ∧ TouchPair f x a b x (inv R)
        ∧ Occ f x R ∧ ¬ Occ x x R)
      ≤ cnt (m := m) K (fun R ↦ SwBad c c' s h a b x R ∧ B9 x f a b R) :=
    cnt_le fun R _ hh ↦ ⟨hh.1, Or.inr hh.2.1⟩
  rw [h1] at h0
  constructor <;> omega

theorem B9_comm (x f a b : Fin n) (R : PRect m n) : B9 x f b a R ↔ B9 x f a b R := by
  unfold B9 TouchPair
  tauto

/-- **Lemma `lem:9`.** Let `x = y = K`, `f ∉ {c, c'}` a free column, `a = t`, `b = t'` free
symbols and `D(v) = P(E ∩ U_{vb}) - P(E ∩ U_{va})` with `E = Link R c c' s h`. Then
`|D_{K+1}(f) - D_{K+1}(x)| ≤ [P_K(Z⁺(x) ∩ B₉) + P_K(Z⁻(x) ∩ B₉)] / ā_K`, stated for the
counts (in `ℤ`). Here `Z⁻(x) = SwBad c c' s h a b x`, and `Z⁺(x)` is replaced by its image
`SwBad c c' s h b a x` under the switch `ȷ_x`. -/
theorem D_matched_free {K : ℕ} {x c c' f s h a b : Fin n} (hx : x.val = K)
    (hc : K + 1 ≤ c.val) (hc' : K + 1 ≤ c'.val) (hf : K + 1 ≤ f.val) (hfc : f ≠ c)
    (hfc' : f ≠ c') (ha : K + 1 ≤ a.val) (hb : K + 1 ≤ b.val) :
    |((cnt (m := m) (K + 1) (fun R ↦ Link R c c' s h ∧ Occ f b R) : ℤ)
          - cnt (m := m) (K + 1) (fun R ↦ Link R c c' s h ∧ Occ f a R))
        - ((cnt (m := m) (K + 1) (fun R ↦ Link R c c' s h ∧ Occ x b R) : ℤ)
          - cnt (m := m) (K + 1) (fun R ↦ Link R c c' s h ∧ Occ x a R))|
      ≤ (cnt (m := m) K (fun R ↦ SwBad c c' s h b a x R ∧ B9 x f a b R) : ℤ)
        + cnt (m := m) K (fun R ↦ SwBad c c' s h a b x R ∧ B9 x f a b R) := by
  have h1 := cnt_link_occ_sub (m := m) (c := c) (c' := c') (s := s) (h := h) (v := f) ha hb
  have h2 := cnt_link_occ_sub (m := m) (c := c) (c' := c') (s := s) (h := h) (v := x) ha hb
  have h3 := swBad_matched (m := m) (s := s) (h := h) hx hc hc' hf hfc hfc' ha hb
  have h4 := swBad_matched (m := m) (s := s) (h := h) hx hc hc' hf hfc hfc' hb ha
  have h5 : cnt (m := m) K (fun R ↦ SwBad c c' s h b a x R ∧ B9 x f b a R)
      = cnt (m := m) K (fun R ↦ SwBad c c' s h b a x R ∧ B9 x f a b R) :=
    cnt_congr fun R _ ↦ and_congr Iff.rfl (B9_comm x f a b R)
  rw [h5] at h4
  rw [abs_le]
  constructor <;> omega

end Erdos725Proof.Setting
