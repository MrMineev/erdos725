import LatinAsymptotics

/-!
# Axiom check

Run `lake env lean Check.lean` after `lake build`. Each line of the output must list exactly
`propext`, `Classical.choice`, `Quot.sound`.
-/

#print axioms LatinAsymptotics.mainStatement
#print axioms LatinAsymptotics.log_L_two_sided
#print axioms LatinAsymptotics.intercalate_log_bound
#print axioms LatinAsymptotics.rect_lower
#print axioms LatinAsymptotics.rect_upper
#print axioms LatinAsymptotics.rect_log_explicit
#print axioms LatinAsymptotics.rect_asymptotic
#print axioms LatinAsymptotics.rect_closed_explicit
#print axioms LatinAsymptotics.rect_closed_asymptotic
#print axioms LatinAsymptotics.rect_closed_isLittleO
#print axioms LatinAsymptotics.latinRectangle_asymptotic
#print axioms LatinAsymptotics.log_L_sub_log_godsilMcKay_le
