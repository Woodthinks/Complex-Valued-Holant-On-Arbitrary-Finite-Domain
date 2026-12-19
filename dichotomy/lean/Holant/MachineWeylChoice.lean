import Holant.MachineWeylGroups
import Holant.MachineOptions

/-!
# Uniform selection of both group laws and Pauli coordinates

The catalogue includes every additive group of the bounded sizes,
with repetitions allowed. A simultaneous extension degree works for
every combination of the two group structures. A successful geometric
choice can consequently be found by a single finite disjunction.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.Weyl
open Matrix Quadratic

abbrev Choice (d : ℕ) := Catalogue d × Catalogue d
abbrev Choices (D : Type) {d : ℕ} (s : Choice d) := Entry D s.1.T s.2.T

variable {D I k : Type} [Fintype D] [Fintype I] [DecidableEq D] {d : ℕ}

def Applicable (d : ℕ) [Field k] (Q : I → Matrix (D × D) (D × D) k) :=
  ∃ (G B : Type) (_ : Fintype G) (_ : AddCommGroup G) (_ : AddCommGroup B)
    (_ : Fintype B) (_ : DecidableEq G),
    Fintype.card G ≤ d ∧ Fintype.card B ≤ d ∧ HasChart G B Q

def systems (D I : Type) [Fintype D] [Fintype I] [DecidableEq D] (s : Choice d) :=
  equations D I s.1.T s.2.T

theorem Applicable.member [Field k] {Q : I → Matrix (D × D) (D × D) k}
    (h : Applicable d Q) :
    ∃ (s : Choice d) (w : Choices D s → k), (systems D I s).Holds (data Q) w := by
  obtain ⟨G,B,_,_,_,_,_,hg,hb,U,V,P,z⟩ := h
  obtain ⟨i,⟨e⟩⟩ := Catalogue.all G hg
  obtain ⟨j,⟨f⟩⟩ := Catalogue.all B hb
  exact ⟨(i,j),_,witness (z.rename_types e f)⟩

variable {X : Type} {K L Ω : X → Type} {enc : X → Word}
  [∀ x, Field (K x)] [∀ x, Field (L x)] [∀ x, Algebra (K x) (L x)] [∀ x, Fintype (L x)]
  [∀ x, Field (Ω x)] [∀ x, Algebra (K x) (Ω x)]
  {e : Index K} {f : Index L} {n : ℕ}

theorem uniform (d : ℕ) (D I : Type) [Fintype D] [Fintype I] [DecidableEq D]
    (K Ω : X → Type) [∀ x, Field (K x)] [∀ x, Fintype (K x)]
    [∀ x, Field (Ω x)] [∀ x, Algebra (K x) (Ω x)] [∀ x, IsAlgClosed (Ω x)] :
    ∃ n : ℕ, 0 < n ∧ ∀ s : Choice d, (systems D I s).Sufficient K Ω n := by
  classical
  exact System.common (systems D I) K Ω

set_option maxHeartbeats 700000 in
theorem find (pos : 0 < d) (bound : ∀ s : Choice d, (systems D I s).Sufficient K Ω n)
    (g : Extension.Indexed enc e f) (hd : ∀ x, n ∣ Module.finrank (K x) (L x))
    {Q : ∀ x, I → Matrix (D × D) (D × D) (K x)}
    (hq : ∀ i, MatRead enc e (fun x => Q x i))
    (h : ∀ x, Applicable d (fun i => (Q x i).map (algebraMap (K x) (Ω x)))) :
    ∃ (s : X → Choice d) (w : ∀ x, Choices D (s x) → L x),
      Known false (fun _ => True) enc s ∧ System.Visible enc f s w ∧
      ∀ x, (systems D I (s x)).Holds (algebraMap (K x) (L x) ∘ data (Q x)) (w x) := by
  classical
  obtain ⟨c,_⟩ := Catalogue.all (Fin 1) (d := d) (by rw [Fintype.card_fin]; omega)
  let _ : Nonempty (Catalogue d) := ⟨c⟩
  have eq : Read enc e (fun x => data (Q x)) := fun t => hq t.1 t.2.1 t.2.2
  apply System.options (systems D I) bound g hd eq
  intro x
  rw [show algebraMap (K x) (Ω x) ∘ data (Q x) =
    data (fun i => (Q x i).map (algebraMap (K x) (Ω x))) from rfl]
  exact (h x).member

end Holant.Oracle.Chart.Weyl
