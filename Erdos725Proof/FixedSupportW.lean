import Erdos725Proof.Identities

/-!
# Switching for weighted permutations (paper, Section 7, Lemma `lem:W`)

Let `S` be a square matrix indexed by `ι`. A permutation `π` of `ι` has the weight
`permWeight S π = ∏ i, S i (π i)`, and `permQ S π` is the matrix `Q_π[a, b] = S[a, π b]`.
A walk with `L` arcs is a function `q : Fin (L + 1) → ι`; its weight for a matrix `Q` is
`walkWeight Q q = ∏ i, Q (q i) (q (i + 1))`.

The main result is `switching_identity` (Lemma `lem:W`): for a set `Z` of rows, a map `τ` (the
partial permutation on `Z`), an entry `(x, s)` and `ℓ = m + 1 ≥ 2`,
`∑_{π ∋ (x,s)} w(π) W(π) = S[x,s] ∑_{π ∌ (x,s)} w(π) W'(π)`,
the sums being over the permutations which agree with `τ` on `Z`.

The paper assumes that `S` is doubly stochastic, that `S[x,s] > 0`, that `x ∉ Z` and that `s` is
not an image of `Z`. None of these hypotheses is needed for the identity, and they are not
assumed here.
-/

open Finset

namespace Erdos725Proof.FixedSupport

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The weight `w(π) = ∏ i, S[i, π i]` of a permutation. -/
def permWeight (S : Matrix ι ι ℝ) (π : Equiv.Perm ι) : ℝ := ∏ i, S i (π i)

/-- The matrix `Q_π[a, b] = S[a, π b]`. -/
def permQ (S : Matrix ι ι ℝ) (π : Equiv.Perm ι) : Matrix ι ι ℝ := Matrix.of fun a b ↦ S a (π b)

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem permQ_apply (S : Matrix ι ι ℝ) (π : Equiv.Perm ι) (a b : ι) :
    permQ S π a b = S a (π b) := rfl

/-- The weight `∏ i, Q[q i, q (i + 1)]` of the walk `q 0, …, q L`. -/
def walkWeight (Q : Matrix ι ι ℝ) {L : ℕ} (q : Fin (L + 1) → ι) : ℝ :=
  ∏ i : Fin L, Q (q i.castSucc) (q i.succ)

/-- The permutations which agree with `τ` on `Z`. -/
def agree (Z : Finset ι) (τ : ι → ι) : Finset (Equiv.Perm ι) :=
  univ.filter fun π ↦ ∀ z ∈ Z, π z = τ z

theorem mem_agree {Z : Finset ι} {τ : ι → ι} {π : Equiv.Perm ι} :
    π ∈ agree Z τ ↔ ∀ z ∈ Z, π z = τ z := by
  simp [agree]

/-- The sequences `p 0, …, p L` of distinct elements outside `Z`. -/
def simpleTuples (Z : Finset ι) (L : ℕ) : Finset (Fin (L + 1) → ι) :=
  univ.filter fun p ↦ Function.Injective p ∧ ∀ i, p i ∉ Z

theorem mem_simpleTuples {Z : Finset ι} {L : ℕ} {p : Fin (L + 1) → ι} :
    p ∈ simpleTuples Z L ↔ Function.Injective p ∧ ∀ i, p i ∉ Z := by
  simp [simpleTuples]

/-- `W(π)`: the total `Q_π`-weight of the closed walks `x = x_0, x_1, …, x_{m+1} = x` with
`x_0, …, x_m` distinct and outside `Z`. The walk is given by `p = (x_0, …, x_m)`. -/
def closedWalkSum (S : Matrix ι ι ℝ) (Z : Finset ι) (x : ι) (m : ℕ) (π : Equiv.Perm ι) : ℝ :=
  ∑ p ∈ (simpleTuples Z m).filter (fun p ↦ p 0 = x),
    walkWeight (permQ S π) (Fin.snoc p (p 0) : Fin (m + 1 + 1) → ι)

/-- `W'(π)`: the total `Q_π`-weight of the walks `π⁻¹ s = z_0, …, z_m = x` (with `m` arcs) whose
vertices are distinct and outside `Z`. -/
def openWalkSum (S : Matrix ι ι ℝ) (Z : Finset ι) (x s : ι) (m : ℕ) (π : Equiv.Perm ι) : ℝ :=
  ∑ z ∈ (simpleTuples Z m).filter (fun z ↦ z 0 = π.symm s ∧ z (Fin.last m) = x),
    walkWeight (permQ S π) z

omit [Fintype ι] in
/-- The cyclic permutation `p 0 → p 1 → ⋯ → p m → p 0` of an injective sequence. -/
theorem exists_cycle {m : ℕ} (p : Fin (m + 1) → ι) (hp : Function.Injective p) :
    ∃ c : Equiv.Perm ι, (∀ i : Fin m, c (p i.castSucc) = p i.succ) ∧
      c (p (Fin.last m)) = p 0 ∧ ∀ j, (∀ i, p i ≠ j) → c j = j := by
  have hnd : (List.ofFn p).Nodup := List.nodup_ofFn.mpr hp
  have hlen : (List.ofFn p).length = m + 1 := List.length_ofFn
  refine ⟨(List.ofFn p).formPerm, fun i ↦ ?_, ?_, fun j hj ↦ ?_⟩
  · have h := List.formPerm_apply_getElem (List.ofFn p) hnd i.val (by rw [hlen]; omega)
    simp only [List.getElem_ofFn, hlen] at h
    have e1 : (⟨i.val, by omega⟩ : Fin (m + 1)) = i.castSucc := rfl
    have e2 : (⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = i.succ := by
      ext; simp [Nat.mod_eq_of_lt]
    rw [e1, e2] at h
    exact h
  · have h := List.formPerm_apply_getElem (List.ofFn p) hnd m (by rw [hlen]; omega)
    simp only [List.getElem_ofFn, hlen] at h
    have e1 : (⟨m, by omega⟩ : Fin (m + 1)) = Fin.last m := rfl
    have e2 : (⟨(m + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = 0 := by
      ext; simp
    rw [e1, e2] at h
    exact h
  · apply List.formPerm_apply_of_notMem
    intro hmem
    obtain ⟨i, hi⟩ := (List.mem_ofFn' _ _).mp hmem
    exact hj i hi

/-- Composing with a permutation `c` supported in `T` changes the weight only in the rows
of `T`. -/
theorem permWeight_mul (S : Matrix ι ι ℝ) (π c : Equiv.Perm ι) (T : Finset ι)
    (hc : ∀ j, j ∉ T → c j = j) :
    permWeight S (π * c) * ∏ j ∈ T, S j (π j) = permWeight S π * ∏ j ∈ T, S j (π (c j)) := by
  unfold permWeight
  rw [← prod_mul_prod_compl T (fun j ↦ S j ((π * c) j)),
    ← prod_mul_prod_compl T (fun j ↦ S j (π j))]
  have h : ∏ j ∈ Tᶜ, S j ((π * c) j) = ∏ j ∈ Tᶜ, S j (π j) :=
    prod_congr rfl fun j hj ↦ by rw [Equiv.Perm.mul_apply, hc j (mem_compl.mp hj)]
  rw [h]
  simp only [Equiv.Perm.mul_apply]
  ring

/-- The weight identity behind Lemma `lem:W`, for one closed walk. -/
theorem weight_switch (S : Matrix ι ι ℝ) {m : ℕ} (p : Fin (m + 1) → ι)
    (hp : Function.Injective p) (c : Equiv.Perm ι)
    (hc1 : ∀ i : Fin m, c (p i.castSucc) = p i.succ) (hc2 : c (p (Fin.last m)) = p 0)
    (hc3 : ∀ j, (∀ i, p i ≠ j) → c j = j) (π : Equiv.Perm ι) :
    permWeight S π * walkWeight (permQ S π) (Fin.snoc p (p 0) : Fin (m + 1 + 1) → ι)
      = S (p 0) ((π * c) (p (Fin.last m)))
        * (permWeight S (π * c) * walkWeight (permQ S (π * c)) (p ∘ Fin.rev)) := by
  have hT : ∀ j, j ∉ univ.image p → c j = j := by
    intro j hj
    refine hc3 j fun i hi ↦ hj ?_
    rw [← hi]
    exact mem_image_of_mem p (mem_univ i)
  have key := permWeight_mul S π c (univ.image p) hT
  rw [prod_image fun a _ b _ h ↦ hp h, prod_image fun a _ b _ h ↦ hp h] at key
  have h1 : walkWeight (permQ S π) (Fin.snoc p (p 0) : Fin (m + 1 + 1) → ι)
      = ∏ i, S (p i) (π (c (p i))) := by
    unfold walkWeight
    refine prod_congr rfl fun i _ ↦ ?_
    rw [permQ_apply, Fin.snoc_castSucc]
    congr 2
    induction i using Fin.lastCases with
    | last => rw [Fin.succ_last, Fin.snoc_last, hc2]
    | cast k => rw [Fin.succ_castSucc, Fin.snoc_castSucc, hc1]
  have h2 : ∏ i, S (p i) (π (p i))
      = S (p 0) ((π * c) (p (Fin.last m))) * walkWeight (permQ S (π * c)) (p ∘ Fin.rev) := by
    rw [Fin.prod_univ_succ, Equiv.Perm.mul_apply, hc2]
    congr 1
    unfold walkWeight
    rw [← Equiv.prod_comp Fin.revPerm]
    refine prod_congr rfl fun i _ ↦ ?_
    simp only [Fin.revPerm_apply, Function.comp_apply, permQ_apply, Equiv.Perm.mul_apply,
      Fin.rev_castSucc, Fin.rev_succ, hc1]
  rw [h1, ← key, h2]
  ring

/-- **Lemma `lem:W` (switching for weighted permutations).** Let `ℓ = m + 1 ≥ 2`. Then
`∑_{π ∋ (x,s)} w(π) W(π) = S[x,s] ∑_{π ∌ (x,s)} w(π) W'(π)`, where both sums are over the
permutations agreeing with `τ` on `Z`, `W(π) = closedWalkSum S Z x m π` is the total
`Q_π`-weight of the closed walks of length `ℓ` at `x` with distinct vertices outside `Z`, and
`W'(π) = openWalkSum S Z x s m π` is the total `Q_π`-weight of the walks with `ℓ - 1` arcs from
`π⁻¹ s` to `x` with distinct vertices outside `Z`. -/
theorem switching_identity (S : Matrix ι ι ℝ) (Z : Finset ι) (τ : ι → ι) (x s : ι) {m : ℕ}
    (hm : 1 ≤ m) :
    ∑ π ∈ (agree Z τ).filter (fun π ↦ π x = s), permWeight S π * closedWalkSum S Z x m π
      = S x s * ∑ π ∈ (agree Z τ).filter (fun π ↦ π x ≠ s),
          permWeight S π * openWalkSum S Z x s m π := by
  have hL : ∑ π ∈ (agree Z τ).filter (fun π ↦ π x = s), permWeight S π * closedWalkSum S Z x m π
      = ∑ p ∈ (simpleTuples Z m).filter (fun p ↦ p 0 = x),
          ∑ π ∈ (agree Z τ).filter (fun π ↦ π x = s),
            permWeight S π * walkWeight (permQ S π) (Fin.snoc p (p 0) : Fin (m + 1 + 1) → ι) := by
    simp only [closedWalkSum, mul_sum]
    exact sum_comm
  have hR : ∑ π ∈ (agree Z τ).filter (fun π ↦ π x ≠ s), permWeight S π * openWalkSum S Z x s m π
      = ∑ p ∈ (simpleTuples Z m).filter (fun p ↦ p 0 = x),
          ∑ π ∈ (agree Z τ).filter (fun π ↦ π x ≠ s ∧ π (p (Fin.last m)) = s),
            permWeight S π * walkWeight (permQ S π) (p ∘ Fin.rev) := by
    simp only [openWalkSum, mul_sum]
    rw [sum_comm' (s' := fun z ↦ (agree Z τ).filter (fun π ↦ π x ≠ s ∧ z 0 = π.symm s))
      (t' := (simpleTuples Z m).filter (fun z ↦ z (Fin.last m) = x))]
    · refine sum_bij' (fun z _ ↦ z ∘ Fin.rev) (fun p _ ↦ p ∘ Fin.rev) ?_ ?_ ?_ ?_ ?_
      · intro z hz
        simp only [mem_filter, mem_simpleTuples] at hz ⊢
        refine ⟨⟨hz.1.1.comp Fin.rev_injective, fun i ↦ hz.1.2 _⟩, ?_⟩
        simpa using hz.2
      · intro p hp
        simp only [mem_filter, mem_simpleTuples] at hp ⊢
        refine ⟨⟨hp.1.1.comp Fin.rev_injective, fun i ↦ hp.1.2 _⟩, ?_⟩
        simpa using hp.2
      · intro z _; ext i; simp
      · intro p _; ext i; simp
      · intro z _
        have e : (z ∘ Fin.rev) ∘ Fin.rev = z := by ext i; simp
        rw [e]
        refine sum_congr ?_ fun _ _ ↦ rfl
        ext π
        simp only [mem_filter, Function.comp_apply, Fin.rev_last, and_congr_right_iff]
        intro _ _
        rw [Equiv.eq_symm_apply]
    · intro π z
      simp only [mem_filter]
      tauto
  rw [hL, hR, mul_sum]
  refine sum_congr rfl fun p hp ↦ ?_
  simp only [mem_filter, mem_simpleTuples] at hp
  obtain ⟨⟨hinj, hZ⟩, hx⟩ := hp
  obtain ⟨c, hc1, hc2, hc3⟩ := exists_cycle p hinj
  have hcZ : ∀ z ∈ Z, c z = z := fun z hz ↦ hc3 z fun i hi ↦ hZ i (hi ▸ hz)
  have hlast : p (Fin.last m) ≠ x := by
    rw [← hx]
    intro h
    have := congrArg Fin.val (hinj h)
    simp at this
    omega
  rw [mul_sum]
  refine sum_bij' (fun π _ ↦ π * c) (fun π _ ↦ π * c⁻¹) ?_ ?_ ?_ ?_ ?_
  · intro π hπ
    simp only [mem_filter, mem_agree] at hπ ⊢
    have h1 : (π * c) (p (Fin.last m)) = s := by
      rw [Equiv.Perm.mul_apply, hc2, hx, hπ.2]
    refine ⟨fun z hz ↦ ?_, fun h ↦ ?_, h1⟩
    · rw [Equiv.Perm.mul_apply, hcZ z hz, hπ.1 z hz]
    · exact hlast ((π * c).injective (h1.trans h.symm))
  · intro π hπ
    simp only [mem_filter, mem_agree] at hπ ⊢
    refine ⟨fun z hz ↦ ?_, ?_⟩
    · have : c⁻¹ z = z := by
        rw [Equiv.Perm.inv_eq_iff_eq, hcZ z hz]
      rw [Equiv.Perm.mul_apply, this, hπ.1 z hz]
    · have : c⁻¹ x = p (Fin.last m) := by
        rw [Equiv.Perm.inv_eq_iff_eq, hc2, hx]
      rw [Equiv.Perm.mul_apply, this, hπ.2.2]
  · intro π _; simp
  · intro π _; simp
  · intro π hπ
    simp only [mem_filter] at hπ
    rw [weight_switch S p hinj c hc1 hc2 hc3 π, Equiv.Perm.mul_apply, hc2, hx, hπ.2]

end Erdos725Proof.FixedSupport
