import Holant.MachineFieldExtension
import Holant.MachineFieldModel

/-!
# Descent of exact observables

The solver can choose a single fixed positive extension degree at any
point, compute the image of the desired ground-field observable there,
and recover the ground-field value. This applies in particular to the
scalar obtained after a sequence of block refinements.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle
variable {X : Type} {enc : X → Word} {K : X → Type} {e : Index K}
variable [∀ x, Field (K x)] [∀ x, Fintype (K x)]
variable (p : X → ℕ) [∀ x, Fact (p x).Prime] [∀ x, CharP (K x) (p x)]
variable (g : e.RingOps false (fun _ => True) enc)
include g

theorem Extension.enlarge (n : ℕ) (hn : 0 < n) {a : ∀ x, K x}
    (h : ∀ (L : X → Type) [∀ x, Field (L x)] [∀ x, Fintype (L x)]
      [∀ x, DecidableEq (L x)] [∀ x, Algebra (K x) (L x)] [∀ x, CharP (L x) (p x)]
      (f : Index L), Extension.Indexed enc e f →
      (∀ x, Module.finrank (K x) (L x) = n) →
      f.Item false (fun _ => True) enc (fun x => algebraMap (K x) (L x) (a x))) :
    e.Item false (fun _ => True) enc a := by
  classical
  let _ : NeZero n := ⟨hn.ne'⟩
  let L := fun x => FiniteField.Extension (K x) (p x) n
  let _ : ∀ x, Fintype (L x) := fun _ => Fintype.ofFinite _
  let _ : ∀ x, CharP (L x) (p x) := fun x =>
    charP_of_injective_algebraMap (algebraMap (K x) (L x)).injective _
  have hd (x) : Module.finrank (K x) (L x) = n :=
    FiniteField.finrank_extension (K x) (p x) n
  obtain ⟨f,c⟩ := Extension.extend p g n hd
  exact c.down (h L f c hd)

namespace Modular
open Integral

variable {D : Type} [DecidableEq D] [Fintype D] {F : Alphabet D} (T : Model F)

omit g in
theorem network_map {k l : Type} [CommRing k] [CommRing l] (ρ : AdjoinRoot T.poly →+* k)
    (G : Instance F) (φ : k →+* l) :
    φ (network T ρ G) = network T (φ.comp ρ) G := by
  simp only [network,Wiring.eval,Wiring.term,map_sum,map_prod,RingHom.comp_apply]

theorem enlarged (n : ℕ) (hn : 0 < n) (G : X → Instance F)
    (ρ : ∀ x, AdjoinRoot T.poly →+* K x)
    (hρ : ∀ a, e.Item false (fun _ => True) enc (fun x => ρ x a))
    (h : ∀ (L : X → Type) [∀ x, Field (L x)] [∀ x, Fintype (L x)]
      [∀ x, DecidableEq (L x)] [∀ x, Algebra (K x) (L x)] [∀ x, CharP (L x) (p x)]
      (f : Index L), Extension.Indexed enc e f →
      (∀ x, Module.finrank (K x) (L x) = n) →
      (∀ a, f.Item false (fun _ => True) enc
        (fun x => ((algebraMap (K x) (L x)).comp (ρ x)) a)) →
      f.Item false (fun _ => True) enc (fun x =>
        network T ((algebraMap (K x) (L x)).comp (ρ x)) (G x))) :
    e.Item false (fun _ => True) enc (fun x => network T (ρ x) (G x)) := by
  apply Extension.enlarge p g n hn
  intro L _ _ _ _ _ f c d
  exact (h L f c d (fun a => c.embed id _ (.identity _) (hρ a))).cong
    (fun x => (network_map T (ρ x) (G x) _).symm)

end Modular
end Holant.Oracle
