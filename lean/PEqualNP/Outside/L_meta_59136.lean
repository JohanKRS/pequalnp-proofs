import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59136

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.or, [3, 10]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [6, 13]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [8, 12]⟩,
    ⟨.or, [14, 16]⟩,
    ⟨.or, [15, 17]⟩,
    ⟨.not, [18]⟩], 19⟩

end PEqualNP.Outside.L_meta_59136

theorem PEqualNP.Outside.L_meta_59136 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4343993 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59136.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_59136.witness]
