import Holant.MachineWeylSpecialization
import Holant.MachineFiniteExtend
import Holant.MachineCutMany

/-!
# Chart search from the unordered copy tensor

The projection labels can vary with the input. The machine first
finds an arbitrary ordering of the prescribed cardinality. Uniqueness
for copy tensors transfers both feasibility and the fitting equations.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Holant.Oracle.Chart.Weyl.Table
open Matrix
variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {d n b : ℕ} {enc : X → Word}
  {K L Ω I : X → Type} [∀ x, Fintype (I x)]
  [∀ x, Field (K x)] [∀ x, Field (L x)] [∀ x, Algebra (K x) (L x)] [∀ x, Fintype (L x)]
  [∀ x, Field (Ω x)] [∀ x, Algebra (K x) (Ω x)] {e : Index K} {f : Index L}

theorem from_copy (hl : Fintype.card D ≤ d)
    (bound : ∀ s : Choice (Fintype.card D), (systems D (Fin b) s).Sufficient K Ω n)
    (g : Extension.Indexed enc e f) (hd : ∀ x, n ∣ Module.finrank (K x) (L x))
    {p : X → ℕ} [∀ x, CharP (L x) (p x)] (hp : ∀ x, d < p x)
    {Q : ∀ x, I x → Matrix (D × D) (D × D) (K x)}
    (size : ∀ x, Fintype.card (I x) = b)
    (cut : ∀ x, Cut (Q x))
    (hq : MatRead enc e (fun x => Cut.copy (Q x)))
    (h : ∀ x, Applicable (Fintype.card D) (fun i => (Q x i).map (algebraMap (K x) (Ω x)))) :
    ∃ u : ∀ x, Table d D (L x), Window enc f (D := fun _ => D) u ∧
      ∀ x, Fintype.card (u x).tag.2.T ≤ Fintype.card D ∧
        (u x).Fits (fun i => (Q x i).map (algebraMap (K x) (L x))) := by
  have t (x) : ∃ M : Fin b → Matrix (D × D) (D × D) (K x), Cut M ∧
      Cut.copy (Q x) = Cut.copy M := by
    let r := (Fintype.equivFinOfCardEq (size x)).symm
    exact ⟨Q x ∘ r,⟨fun i => (cut x).idem _,fun i j hij => (cut x).orth _ _
      (r.injective.ne hij),fun i => (cut x).live _⟩,(r.sum_comp _).symm⟩
  obtain ⟨P,hp',z⟩ := Cut.search g.ground hq t
  have a (x) : Applicable (Fintype.card D)
      (fun i => (P x i).map (algebraMap (K x) (Ω x))) := by
    apply (h x).cover
    intro i
    obtain ⟨j,hj⟩ := (cut x).match_one (z x).1 (z x).2 i
    exact ⟨j,by rw [hj]⟩
  obtain ⟨u,hu,v⟩ := exact_size hl bound g hd hp hp' a
  refine ⟨u,hu,fun x => ⟨(v x).1,?_⟩⟩
  apply Coordinates.cover (v x).2
  intro i
  obtain ⟨j,hj⟩ := (z x).1.match_one (cut x) (z x).2.symm i
  exact ⟨j,by rw [hj]⟩

end Holant.Oracle.Chart.Weyl.Table
