import Holant.ScalarBranches

/-! All prescribed branches survive on a single refinement. The
number of extra sheets can be chosen from the state dimension,
the number of edges and the number of probes alone. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Holant.PhaseFlow.Network
open Matrix Finset Many.Local Pauli Pauli.Change
open scoped Classical
variable {V E Ω B T D : Type} {L : E → Type} {A I : V → Type}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)] [Fintype D] [DecidableEq D] [Nonempty D]
    [Fintype B] [Fintype Ω] [DecidableEq Ω]
    {P : Network L A} {n : T → Cell A → ℕ}
    {pin : (Σ v,I v) ≃ E × Bool} {M : ∀ e,L e → Channel.Op D}
    {f : ∀ v,(I v → D) → ℂ}
    {g : ∀ v,A v → (I v → D) → ℂ}

namespace Cover
variable (F : P.Cover n B Ω) (R : Branches P pin M f g)

def refineBy (a : Many.Sheets (Ω × E)) : P.Cover n B (Fin a.n × Ω) :=
  F.lift Prod.snd (repeatEdge F.edge a) (fun _ _ => rfl)

omit [DecidableEq D] [Nonempty D] [DecidableEq V]
    [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)] in
theorem refined_trace (a : Many.Sheets (Ω × E)) (t : T) (b : B) :
    trace ((F.refineBy a).pack pin g t b) = a.value (F.pack pin g t b) :=
  repeat_trace pin F.edge (F.graph g t b) a

def Visible (pin : (Σ v,I v) ≃ E × Bool) (g : ∀ v,A v → (I v → D) → ℂ) :=
  ∀ t b, trace (F.pack pin g t b) ≠ 0

end Cover

def Bound (D : Type) [Fintype D] [DecidableEq D] (c j : ℕ) :=
  (Many.sheet_bound D c j).choose

namespace Cover
variable (F : P.Cover n B Ω) (R : Branches P pin M f g) [Fintype T]

include R in
theorem visible_size {c j : ℕ} (hc : Fintype.card Ω * Fintype.card E ≤ c)
    (hj : Fintype.card T * Fintype.card B ≤ j) :
    ∃ a : Many.Sheets (Ω × E),0 < a.n ∧ a.n ≤ Bound D c j ∧ (F.refineBy a).Visible pin g := by
  obtain ⟨a,hp,hb,ha⟩ := (Many.sheet_bound D c j).choose_spec (Ω × E) (T × B)
    (by rwa [Fintype.card_prod]) (by rwa [Fintype.card_prod]) (fun j => F.pack pin g j.1 j.2)
    (fun _ => F.pack_balanced R _ _) (fun _ => F.pack_live R _ _)
  exact ⟨a,hp,hb,fun t b => (F.refined_trace a t b).trans_ne (ha (t,b))⟩

end Cover
end Holant.PhaseFlow.Network
