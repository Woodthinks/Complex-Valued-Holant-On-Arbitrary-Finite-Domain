import Holant.CartanWires

/-! A self-centralizing subspace on a product is a product of
self-centralizing subspaces. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Cartan.Network
open LinearMap Module Brackets
open scoped Classical
variable {W J : Type} {I : W → Type} {A : ∀ v, I v → Type}
    [∀ v i, AddCommGroup (A v i)] [∀ v i, Module ℝ (A v i)]
    {B : ∀ v i, Brackets (A v i)} {Q : ∀ v i, Form (A v i)}

variable (L : Submodule ℝ (Ports A))

def fibre (v : W) (i : I v) : Submodule ℝ (A v i) :=
  L.map ((LinearMap.proj i).comp (LinearMap.proj v))

theorem fibre_iff (v : W) (i : I v) (x : A v i) :
    x ∈ fibre L v i ↔ ∃ z ∈ L, z v i = x := Iff.rfl

variable (h : (lie B).centralizer L = L)
include h

theorem assemble {x : Ports A} (hx : ∀ v i, x v i ∈ fibre L v i) : x ∈ L := by
  rw [← h]
  intro y hy
  funext v i
  obtain ⟨z,hz,hx⟩ := (fibre_iff L v i _).mp (hx v i)
  have hc : z ∈ (lie B).centralizer L := h.symm ▸ hz
  change (B v i).op (x v i) (y v i) = 0
  rw [← hx]
  exact congrFun (congrFun (hc _ hy) v) i

theorem commutes (v : W) (i : I v) {x y : A v i} (hx : x ∈ fibre L v i) (hy : y ∈ fibre L v i) :
    (B v i).op x y = 0 := by
  obtain ⟨z,hz,rfl⟩ := (fibre_iff L v i x).mp hx
  obtain ⟨w,hw,rfl⟩ := (fibre_iff L v i y).mp hy
  have hc : z ∈ (lie B).centralizer L := h.symm ▸ hz
  exact congrFun (congrFun (hc _ hw) v) i

theorem maximal (v : W) (i : I v) :
    (B v i).centralizer (fibre L v i) = fibre L v i := by
  apply le_antisymm _ (fun _ hx _ hy => commutes L h v i hx hy)
  intro x hx
  let f : Ports A := Pi.single v (Pi.single i x)
  have hm : f ∈ (lie B).centralizer L := by
    intro z hz
    funext w j
    change (B w j).op (f w j) (z w j) = 0
    by_cases e : w = v
    · subst w
      by_cases e : j = i
      · subst j
        simpa [f] using hx _ ((fibre_iff L v i _).mpr ⟨z,hz,rfl⟩)
      simp [f,e]
    simp [f,e]
  rw [h] at hm
  exact (fibre_iff L v i _).mpr ⟨f,hm,by simp [f]⟩

theorem single (v : W) (i : I v) {x : A v i} (hx : x ∈ fibre L v i) :
    Pi.single v (Pi.single i x) ∈ L := by
  apply assemble L h
  intro w j
  by_cases e : w = v
  · subst w
    by_cases e : j = i
    · subst j; simpa using hx
    simp [e]
  simp [e]

end Holant.Cartan.Network
