import FrontierResearch.Lambda

namespace FrontierResearch.Controls
open Lambda

def m := Word.atom (.fork .x .x)
def d := Word.app m m
def p := Word.atom (.fork (.fork .x .x) .x)
def q := Word.atom (.fork .x (.fork .x .x))

theorem loop : Step (tr d) (tr d) := .beta _ _

theorem growth : Join (tr (.app p p)) (tr (.app (.app p p) p)) :=
  (unary_join _ _).mp (by decide)

theorem copied : Join (tr (.app q q)) (tr (.app (.app q q) (.app (.app q q) (.app q q)))) := by
  apply (unary_join _ _).mp
  decide

theorem distinct : ¬ Join (tr d) (tr (.app d d)) := by
  rw [← unary_join]
  decide

theorem distinctAtoms : ¬ Join (tr m) (tr (.atom .x)) := by
  rw [← unary_join]
  decide

end FrontierResearch.Controls
