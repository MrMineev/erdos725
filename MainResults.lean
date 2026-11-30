import LatinAsymptotics

/-!
# Main results

The main theorems, stated using only Mathlib and `Erdos725.L` from
`google-deepmind/formal-conjectures`, where `Erdos725.L k n` is the number of `k × n` Latin
rectangles. No definition of this project occurs in the statements.

This file is built by `lake build`, which prints the axioms of all of them. Each must be
exactly `propext`, `Classical.choice`, `Quot.sound`.
-/

open Filter Asymptotics

namespace MainResults

/-- **Latin squares.** The number `L(n,n)` of Latin squares of order `n` satisfies
$\ln L(n,n) = n^2(\ln n - 2) + (\tfrac32 + o(1))\, n \ln n$. -/
theorem latinSquare_asymptotic :
    (fun n : ℕ ↦ Real.log (Erdos725.L n n : ℝ)
        - ((n : ℝ) ^ 2 * (Real.log n - 2) + 3 / 2 * (n : ℝ) * Real.log n))
      =o[atTop] fun n : ℕ ↦ (n : ℝ) * Real.log n :=
  LatinAsymptotics.mainStatement

/-- **Latin rectangles.** Let `k n < n` for all `n ≥ 1`. The number `L(k,n)` of `k × n` Latin
rectangles satisfies
$\ln L(k,n) = \ln\big[(n!)^k \big((n)_k / n^k\big)^n (1 - k/n)^{-n/2} e^{-k/2}\big] + o(n \ln n)$,
where the expression in brackets is the formula of Godsil and McKay and
$(n)_k = n(n-1)\cdots(n-k+1)$ is `Nat.descFactorial n k`. -/
theorem latinRectangle_asymptotic (k : ℕ → ℕ) (hk : ∀ n, 1 ≤ n → k n < n) :
    (fun n : ℕ ↦ Real.log (Erdos725.L (k n) n : ℝ)
        - Real.log
            ((n.factorial : ℝ) ^ k n
              * ((n.descFactorial (k n) : ℝ) / (n : ℝ) ^ k n) ^ n
              * (1 - (k n : ℝ) / n) ^ (-(n : ℝ) / 2)
              * Real.exp (-(k n : ℝ) / 2)))
      =o[atTop] fun n : ℕ ↦ (n : ℝ) * Real.log n :=
  LatinAsymptotics.latinRectangle_asymptotic k hk

/-- The rectangle theorem with explicit constants, for all `k < n`. -/
theorem latinRectangle_explicit (k n : ℕ) (hk : k < n) :
    |Real.log (Erdos725.L k n : ℝ)
        - Real.log
            ((n.factorial : ℝ) ^ k
              * ((n.descFactorial k : ℝ) / (n : ℝ) ^ k) ^ n
              * (1 - (k : ℝ) / n) ^ (-(n : ℝ) / 2)
              * Real.exp (-(k : ℝ) / 2))|
      ≤ 303 / 2 * (n : ℝ) * Real.log n + 198 * n :=
  LatinAsymptotics.log_L_sub_log_godsilMcKay_le k n hk

/-- **Latin rectangles, sharper bound.** For `k ≤ n - 3` the Godsil–McKay formula gives
$\ln L(k,n)$ up to $137\, n \ln\frac{n}{n-k}$. For `k ≤ (1 - η) n` this is `O(n)`. -/
theorem latinRectangle_sharp (k n : ℕ) (hk : k + 3 ≤ n) :
    |Real.log (Erdos725.L k n : ℝ)
        - Real.log
            ((n.factorial : ℝ) ^ k
              * ((n.descFactorial k : ℝ) / (n : ℝ) ^ k) ^ n
              * (1 - (k : ℝ) / n) ^ (-(n : ℝ) / 2)
              * Real.exp (-(k : ℝ) / 2))|
      ≤ 137 * n * Real.log ((n : ℝ) / ((n : ℝ) - k)) :=
  LatinAsymptotics.log_L_sub_log_godsilMcKay_le_log k n hk

/-- For at most `n / 2` rows the error is at most `274 k`. -/
theorem latinRectangle_linear (k n : ℕ) (hk : k + 3 ≤ n) (hk2 : 2 * k ≤ n) :
    |Real.log (Erdos725.L k n : ℝ)
        - Real.log
            ((n.factorial : ℝ) ^ k
              * ((n.descFactorial k : ℝ) / (n : ℝ) ^ k) ^ n
              * (1 - (k : ℝ) / n) ^ (-(n : ℝ) / 2)
              * Real.exp (-(k : ℝ) / 2))|
      ≤ 274 * k :=
  LatinAsymptotics.log_L_sub_log_godsilMcKay_le_linear k n hk hk2

/-- **Row ratio of Latin rectangles.** For `m < n` and `n ≥ 3`, with `d = n - m` and
`λ = n / d`,
$\ln\frac{L(m+1,n)}{L(m,n)} = \ln\big(n!\,(d/n)^n\big) + \frac{m}{2d}$
up to $8\lambda^4 e^{4\lambda}/(n-1)$. The proof is by switching and uses no permanent
bound. -/
theorem latinRectangle_rowRatio (m n : ℕ) (hm : m < n) (hn : 3 ≤ n) :
    |Real.log ((Erdos725.L (m + 1) n : ℝ) / Erdos725.L m n)
        - Real.log (n.factorial * (((n : ℝ) - m) / n) ^ n) - (m : ℝ) / (2 * ((n : ℝ) - m))|
      ≤ 8 * ((n : ℝ) / ((n : ℝ) - m)) ^ 4 * Real.exp (4 * ((n : ℝ) / ((n : ℝ) - m)))
        / ((n : ℝ) - 1) :=
  LatinAsymptotics.Switching.log_row_ratio hm hn

/-- **Latin rectangles, bounded factor.** For `k < n`, `n ≥ 3` and `λ = n / (n - k)` the
Godsil–McKay formula gives $\ln L(k,n)$ up to $9\lambda^4 e^{4\lambda}$. For `k ≤ (1 - η) n`
this is a constant depending only on `η`. -/
theorem latinRectangle_dense (k n : ℕ) (hk : k < n) (hn : 3 ≤ n) :
    |Real.log (Erdos725.L k n : ℝ)
        - Real.log
            ((n.factorial : ℝ) ^ k
              * ((n.descFactorial k : ℝ) / (n : ℝ) ^ k) ^ n
              * (1 - (k : ℝ) / n) ^ (-(n : ℝ) / 2)
              * Real.exp (-(k : ℝ) / 2))|
      ≤ 9 * ((n : ℝ) / ((n : ℝ) - k)) ^ 4 * Real.exp (4 * ((n : ℝ) / ((n : ℝ) - k))) :=
  LatinAsymptotics.Switching.log_L_sub_log_godsilMcKay_le_dense k n hk hn

/-- **Latin rectangles, closed form.** For `k < n`, `n ≥ 3` and `λ = n / (n - k)`,
$$\ln L(k,n)=\ln\Big((n!)^k\Big(\frac{n!}{(n-k)!}\Big)^{2n}\frac{((n-k)n)!}{(n^2)!}\Big)
-\frac k2+\frac k{3n}$$
up to $450\lambda^6e^{8\lambda}(1+\ln n)/(n-1)$. For `k ≤ (1 - η) n` the error is
$O_\eta(\ln n/n)$, so the closed form is asymptotically exact. -/
theorem latinRectangle_closedForm (k n : ℕ) (hk : k < n) (hn : 3 ≤ n) :
    |Real.log (Erdos725.L k n : ℝ)
        - (Real.log
            ((n.factorial : ℝ) ^ k
              * ((n.factorial : ℝ) / ((n - k).factorial : ℝ)) ^ (2 * n)
              * ((((n - k) * n).factorial : ℕ) : ℝ)
              / (((n * n).factorial : ℕ) : ℝ))
          - (k : ℝ) / 2 + k / (3 * (n : ℝ)))|
      ≤ 450 * ((n : ℝ) / ((n : ℝ) - k)) ^ 6 * Real.exp (8 * ((n : ℝ) / ((n : ℝ) - k)))
        * (1 + Real.log n) / ((n : ℝ) - 1) :=
  LatinAsymptotics.Switching.log_L_sub_log_closedForm k n hk hn

end MainResults

#print axioms MainResults.latinSquare_asymptotic
#print axioms MainResults.latinRectangle_asymptotic
#print axioms MainResults.latinRectangle_explicit
#print axioms MainResults.latinRectangle_sharp
#print axioms MainResults.latinRectangle_linear
#print axioms MainResults.latinRectangle_rowRatio
#print axioms MainResults.latinRectangle_dense
#print axioms MainResults.latinRectangle_closedForm
