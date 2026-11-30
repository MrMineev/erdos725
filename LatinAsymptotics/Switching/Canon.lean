import LatinAsymptotics.Switching.TouchRatio
import LatinAsymptotics.Switching.Rules

/-!
# Transport of touching-chain counts to the last three indices
-/

open Finset

namespace LatinAsymptotics.Switching

variable {m n : ℕ}

/-- A permutation fixing the first `J` indices that moves three free indices to three others. -/
theorem exists_perm_three {J : ℕ} {a a' a'' b b' b'' : Fin n} (ha : J ≤ a.val)
    (ha' : J ≤ a'.val) (ha'' : J ≤ a''.val) (hb : J ≤ b.val) (hb' : J ≤ b'.val)
    (hb'' : J ≤ b''.val) (a1 : a ≠ a') (a2 : a ≠ a'') (a3 : a' ≠ a'') (b1 : b ≠ b')
    (b2 : b ≠ b'') (b3 : b' ≠ b'') :
    ∃ π : Equiv.Perm (Fin n), (∀ x : Fin n, x.val < J → π x = x) ∧ π a = b ∧ π a' = b' ∧
      π a'' = b'' := by
  obtain ⟨π, h1, h2⟩ := exists_perm_fix J (fun i ↦ if i = 0 then a else if i = 1 then a' else a'')
    (fun i ↦ if i = 0 then b else if i = 1 then b' else b'') 3
    (fun i _ ↦ by split_ifs <;> assumption)
    (fun i _ ↦ by split_ifs <;> assumption)
    (fun i hi j hj h ↦ by
      interval_cases i <;> interval_cases j <;> simp_all [eq_comm])
    (fun i hi j hj h ↦ by
      interval_cases i <;> interval_cases j <;> simp_all [eq_comm])
  exact ⟨π, h1, by simpa using h2 0 (by omega), by simpa using h2 1 (by omega),
    by simpa using h2 2 (by omega)⟩

/-- The count of a link with a touching chain, for free columns `c`, `c'`, `v` and free
symbols `s`, `g`, `k`, equals the count for the last three indices. -/
theorem cnt_touch_canon (hn : 3 ≤ n) {J : ℕ} (hJ : J ≤ n - 3) {c c' v s g k : Fin n}
    (hc : J ≤ c.val) (hc' : J ≤ c'.val) (hv : J ≤ v.val) (hs : J ≤ s.val) (hg : J ≤ g.val)
    (hk : J ≤ k.val) (c1 : c ≠ c') (c2 : c ≠ v) (c3 : c' ≠ v) (s1 : s ≠ g) (s2 : s ≠ k)
    (s3 : g ≠ k) :
    cnt (m := m) J (fun R ↦ Link R c c' s g ∧ TouchPair g k c c' v R)
        = cnt (m := m) J (TouchEv hn (top' (two_le hn)) (top'' hn) (top'' hn)) ∧
    cnt (m := m) J (fun R ↦ Link R c c' s g ∧ TouchPair k g c c' v R)
        = cnt (m := m) J (TouchEv hn (top'' hn) (top' (two_le hn)) (top'' hn)) := by
  have t1 : top (two_le hn) ≠ top' (two_le hn) := top_ne_top' _
  have t2 : top (two_le hn) ≠ top'' hn := (top''_ne_top hn).symm
  have t3 : top' (two_le hn) ≠ top'' hn := (top''_ne_top' hn).symm
  obtain ⟨π, p0, p1, p2, p3⟩ := exists_perm_three (J := J) hc hc' hv
    (b := top (two_le hn)) (b' := top' (two_le hn)) (b'' := top'' hn)
    (by simp; omega) (by simp; omega) (by simp; omega) c1 c2 c3 t1 t2 t3
  obtain ⟨π', q0, q1, q2, q3⟩ := exists_perm_three (J := J) hs hg hk
    (b := top (two_le hn)) (b' := top' (two_le hn)) (b'' := top'' hn)
    (by simp; omega) (by simp; omega) (by simp; omega) s1 s2 s3 t1 t2 t3
  have hcomp : Compat J π π' := compat_of_fix p0 q0
  constructor
  · rw [← cnt_act hcomp (TouchEv hn (top' (two_le hn)) (top'' hn) (top'' hn))]
    refine cnt_congr fun R hR ↦ ?_
    have hL := (mem_Om.mp hR).1
    have l := link_act (π := π) (π' := π') hL (c := c) (c' := c') (s := s) (g := g)
    have u1 := touch_act (π := π) (π' := π') hL g k v c
    have u2 := touch_act (π := π) (π' := π') hL g k v c'
    simp only [p1, p2, p3, q1, q2, q3] at l u1 u2
    rw [TouchEv, TouchPair, TouchPair, l, u1, u2]
  · rw [← cnt_act hcomp (TouchEv hn (top'' hn) (top' (two_le hn)) (top'' hn))]
    refine cnt_congr fun R hR ↦ ?_
    have hL := (mem_Om.mp hR).1
    have l := link_act (π := π) (π' := π') hL (c := c) (c' := c') (s := s) (g := g)
    have u1 := touch_act (π := π) (π' := π') hL k g v c
    have u2 := touch_act (π := π) (π' := π') hL k g v c'
    simp only [p1, p2, p3, q1, q2, q3] at l u1 u2
    rw [TouchEv, TouchPair, TouchPair, l, u1, u2]

end LatinAsymptotics.Switching
