import Holant.ScalarPlacement
import Holant.ScalarBranches

/-! A displayed table whose values on the selected labels are the
powered contractions of the corresponding conditional states. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Holant.Pauli.Sites.Selection
open ClassicalSum
open Matrix Finset Channel Conditional Gauge Corners Mixing Interpolation Change Assembly
attribute [local instance] tupleSort Family.tupleEq
open Cook.Directed
open scoped MatrixOrder ComplexOrder Classical
variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} (W : N.Selection) (r : N.Toral) [DecidableEq D]


open Many.Local PhaseFlow
variable {E Z T B Ω : Type} [Fintype E] [DecidableEq E] [Fintype Z] [DecidableEq Z]
    {U A : Z → Type} [∀ z,Fintype (U z)] [∀ z,DecidableEq (U z)]
    {pin : (Σ z,U z) ≃ E × Bool} {s : E → Σ v,I v}
    {Q : ∀ z,U z → Placement C D D} {f : ∀ z,(U z → D) → ℂ}
    {g : ∀ z,A z → (U z → D) → ℂ} {P : Network (fun e => W.J (s e)) A}
    {n : T → Cell A → ℕ} [Fintype B] [Fintype Ω] [DecidableEq Ω]
    (F : P.Cover n B Ω)
    (R : P.Branches pin (fun e => (W.item (s e)).E) f g)

include R in
omit [DecidableEq D] in
theorem spectral_entry (t : T) (b : B) :
    W.spectral (liftPin pin F.edge) (fun z : Ω × E => s z.2) (fun z => f z.2) (F.labels t b) =
    trace (F.pack pin g t b) := by
  rw [F.packed_choice R, closed_insert _ _ _ (fun z =>
    (W.item (s z.2)).panel.sectors.idem _)]
  rfl

include R in
theorem controlled (H : Physical S) (h : Tied pin (fun e => N.position (s e)) Q)
    (hf : ∀ z, Available (Q z) S (f z))
    (hl : ∃ t b, trace (F.pack pin g t b) ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ m ≤ Fintype.card (Tuple W.J (fun z : Ω × E => s z.2)) ∧
      ∃ Y : Tuple W.J (fun z : Ω × E => s z.2) → ℂ,
        (W.catalog.family H).has (fun z : Ω × E => s z.2) Y ∧
        ∀ t b, Y (F.labels t b) = trace (F.pack pin g t b) ^ m := by
  have ht : Tied (liftPin pin F.edge) (fun e => N.position (s e.2)) (fun z => Q z.2) :=
    fun p => h ⟨p.1.2,p.2⟩
  obtain ⟨t,b,hb⟩ := hl
  obtain ⟨m,hm,hc,he⟩ := W.spectral_gate (liftPin pin F.edge) (fun z : Ω × E => s z.2)
    (fun z => Q z.2) (fun z => f z.2) H ht (fun z => hf z.2)
    ⟨F.labels t b,(W.spectral_entry F R t b).trans_ne hb⟩
  refine ⟨m,hm,hc,_,he,fun u a => ?_⟩
  rw [W.spectral_entry F R]

end Holant.Pauli.Sites.Selection
