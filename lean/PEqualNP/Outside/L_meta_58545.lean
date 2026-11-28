import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58545

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [4, 9]⟩,
    ⟨.or, [5, 10]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.or, [5, 13]⟩,
    ⟨.and, [0, 14]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [8, 12]⟩,
    ⟨.or, [15, 17]⟩,
    ⟨.or, [16, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_58545

theorem PEqualNP.Outside.L_meta_58545 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2213558 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58545.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_58545.witness]
