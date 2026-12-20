import Holant.ResidueTerminalRouteTables

/-! A global sector selection always reads entries listed in the
independent local tables. The row may repeat either endpoint. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Channel.Filtration.Data.TerminalAlphabet

open Matrix Oracle Oracle.Book Oracle.Chart Oracle.Transfer Oracle.Tour
  ClassicalSum ClassicalSum.Cycle ClassicalSum.Cycle.Transition Physical
open scoped Classical

variable {X D A : Type} [Fintype D] {enc : X → Word} {S : X → Data D}
  {K : X → Type} [∀ x, Field (K x)] {e : Oracle.Index K} {d r w : ℕ}
  (P : ∀ a : HeadRequest S, Fin d → Matrix D D (K a.1)) (bound : d ≤ w)
  (R : ∀ x, (S x).C → Fin d → Fin d → Matrix A A (K x)) (index : Fin r ≃ A)

local notation "U" => sort P bound
local notation "Ends" => fun x : X => End (Data.formalSize (S x) d)
local notation "Row" => fun x : X => Transitions.Row (Schema.D (Oracle.Sorted.schema (U x)))
local notation "SiteOf" => fun (x : X) (s : Ends x) => Sigma.fst (Data.formalIncidence (S x) s)

variable (visit : ∀ (x : X) (s _t : End ((S x).formalSize d)), ((S x).I ((S x).formalIncidence s).1 → Fin d) → Option (Oracle.Transfer.Key d r (K x)))


theorem independent_supported (x : X) (a : Row x) :
    (independentRouteTable P bound R index visit x).supported a := by
  constructor
  · intro s k h
    exact List.mem_filterMap.mpr ⟨selected P (h := bound) x a ((S x).formalWire s),
      List.get_mem _ (a ((S x).formalWire s)),h⟩
  · intro s t k h
    exact List.mem_filterMap.mpr ⟨visitLabels P bound x s a,
      (visitBook x s).complete (visitLabels P bound x s a),h⟩

end Holant.Channel.Filtration.Data.TerminalAlphabet
