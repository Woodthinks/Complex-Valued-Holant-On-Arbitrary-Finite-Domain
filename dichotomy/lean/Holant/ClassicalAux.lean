import Holant.ClassicalPass

/-!
# Auxiliary positions in the support computation

The auxiliary tests need witnesses, not multiplicities. After solving
the conjunction, forget their pins and restore the requested free
values. The weighted program sums only the physical block coordinates.
-/

set_option autoImplicit false

namespace Holant.ClassicalSum

open Transitions
open Learning (Catalog)

attribute [local instance] tupleSort Family.tupleEq

variable {I K : Type} {E : I → Type} [DecidableEq I]

def forget (B : Finset I) (Q : Search E) : Search E :=
  fun p => (Q fun i => if i ∈ B then none else p i).map (Constraint.fill p)

theorem forget_correct (B : Finset I) {Q : Search E} {S : Set (Row E)}
    (h : Searches S Q) : Searches (Tables.hide B S) (forget B Q) := by
  constructor
  · intro p y hy
    obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp hy
    obtain ⟨hs,hp⟩ := h.sound _ _ hx
    refine ⟨⟨x,hs,?_⟩,Constraint.fill_meets _ _⟩
    intro i hi
    have hh : p i = none ∨ p i = some (x i) := by simpa [hi] using hp i
    rcases hh with he|he <;> simp [Constraint.fill,he]
  · rintro p x ⟨⟨y,hy,he⟩,hp⟩
    have hh : Meets (fun i => if i ∈ B then none else p i) y := by
      intro i
      by_cases hi : i ∈ B
      · simp [hi]
      simpa [hi,he i hi] using hp i
    obtain ⟨z,hz⟩ := h.complete _ _ ⟨hy,hh⟩
    exact ⟨_,Option.map_eq_some_iff.mpr ⟨z,hz,rfl⟩⟩

variable [Field K] [DecidableEq K] [Fintype I] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
  {n r : ℕ}

def withAux (L : Catalog E) (d : ℕ) (z : Row E) (cs : Fin n → Constraint E)
    (f : Row E → K) (is : List I) (bs : Fin r → Constraint E) (B : Finset I)
    (g : Row E → K) (js : List I) : K :=
  let a := pass L d (Constraint.universal z) cs f is
  let b := Constraint.withBase (Constraint.view L a) bs
  let Q := forget B (Constraint.joinAll L d b)
  (compute L d Q g js).entry.run g z

namespace Family

variable {σ A : Type} {D : σ → Type} [CommRing A] [IsDomain A]
  [Fintype K] [Fintype σ] [∀ t, Fintype (D t)] [∀ t, DecidableEq (D t)]
  {s : I → σ} (C : Family D) (φ : A →+* ℂ) (ρ : A →+* K)
  {p : ℕ} [CharP K p] (hφ : Function.Injective φ)
  (hp : ∀ t, Fintype.card (D t) < p) (ν : RowTestSupply ρ)
  (L : Catalog (D ∘ s)) {d : ℕ} (hd : ∀ i, Fintype.card (D (s i)) ≤ d+1)
  {z : Tuple D s} {cs : Fin n → Constraint (D ∘ s)} {bs : Fin r → Constraint (D ∘ s)}
  {f g : Tuple D s → K}

include hp hφ hd ν in
theorem withAux_correct
    (hc : ∀ a, C.Valid φ ρ s (cs a)) (hf : C.residue φ ρ s f)
    (he : ∀ x, f x ≠ 0 ↔ ∀ a, (cs a).test x = true)
    (is : List I) (hb : ∀ a, C.Valid φ ρ s (bs a)) (hg : C.residue φ ρ s g) (B : Finset I)
    (he' : ∀ x, g x ≠ 0 ↔ ∃ y, (eliminate f is y ≠ 0 ∧ ∀ a, (bs a).test y = true) ∧
      ∀ i ∉ B, x i = y i)
    (js : List I) :
    withAux L d z cs f is bs B g js = eliminate g js z := by
  have h1 := C.pass_correct φ ρ hφ hp ν L hd hc (C.valid_top φ ρ z) hf
    (fun x => by simpa [Constraint.universal] using he x) is
  have h2 := C.valid_cached φ ρ L h1.1 h1.2
  have h3 := C.join_valid φ ρ hφ hp L hd hb h2
  let a := pass L d (Constraint.universal z) cs f is
  have h4 := forget_correct B h3
  have hh : Tables.hide B {x | (Constraint.view L a).test x = true ∧
      ∀ j, (bs j).test x = true} = nz g := by
    ext x
    change (∃ y, ((Constraint.view L a).test y = true ∧ ∀ j, (bs j).test y = true) ∧
      ∀ i ∉ B, x i = y i) ↔ g x ≠ 0
    rw [he']
    apply exists_congr
    intro y
    exact and_congr (and_congr (membership_correct h1.2.search y) Iff.rfl) Iff.rfl
  rw [hh] at h4
  exact congrFun (compute_correct L hd (C.admits φ ρ hφ hp ν L) hg h4 js).2.entry z

end Family

end Holant.ClassicalSum

