import Holant.ResidueNativeBookFactors
import Holant.MachineRouteLocalUnitRatio

/-! The native toral factor at a physical slot depends only on the
incidence, its local sector and the selected letter. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace Holant.Oracle.Modular.UniformNormalMenus.NormalBook
open Matrix Channel Pauli Cook.Directed Descent Channel.Filtration Many.Restart
  Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed Change Slot.Array
  Holant.Pauli.Torus
open Channel.Filtration.ReplayOp
open scoped Classical

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {G : Instance F} {k : Type} [Field k] {b : ℕ}
  {M J : FiniteForm.Menu} {E : Set ℂ} {y : Physical.Input k D (ports G)}
  {n : EmpiricalScan.NormalModel (Many.ends G) b M (bookPalette D b M J)
    (bookExclusions D b M J E) y}
  (book : NormalBook n)
local notation "W" => n.scan.Selection
local notation "f" => n.scan.r.updated n.scan.adjusted book.original

/-- The unnormalized factor at one incidence and one local sector. -/
def nativePointPart (_book : NormalBook n) (v : Fin G.vertices) (r : ports G v)
    (j : (W).J ⟨v,r⟩) (i : ((W).item ⟨v,r⟩).L.I)
    (u : ((W).item ⟨v,r⟩).L.T j i) : ℂ :=
  let p : Σ v,ports G v := ⟨v,r⟩
  let d := (n.nativeMagnitude p).val ∘ n.scan.r.a p
  let t := (-(n.phase v r).val) ∘ n.scan.r.a p
  (Real.exp (Slot.Toral.axis ((n.scan.diagonal p).label j) i d u) : ℂ) *
    angleUnit (Slot.Toral.axis ((n.scan.diagonal p).label j) i t u)

theorem nativeSlotPart_eq_point (v : Fin G.vertices) (a : Occupied W f v)
    (i : (W).Positions v) (u : (W).Row v a.val i) :
    book.nativeSlotPart v a i u = book.nativePointPart v i.1 (a.val i.1) i.2 u := by
  rfl

theorem nativePointPart_ne_zero (v : Fin G.vertices) (r : ports G v)
    (j : (W).J ⟨v,r⟩) (i : ((W).item ⟨v,r⟩).L.I)
    (u : ((W).item ⟨v,r⟩).L.T j i) : book.nativePointPart v r j i u ≠ 0 := by
  simp [nativePointPart,angleUnit]

/-- For an occupied row, one can normalize its integral slot units at
any chosen letter. Their complex value then has a local expression,
which makes it independent of all other row labels. -/
theorem native_point_normalized_units (v : Fin G.vertices) (a : Occupied W f v)
    (i : (W).Positions v) (reference : (W).Row v a.val i) :
    ∃ h : (W).Row v a.val i → n.place.Aˣ,
      ∀ u,n.place.A.subtype (h u).val =
        book.nativePointPart v i.1 (a.val i.1) i.2 u /
          book.nativePointPart v i.1 (a.val i.1) i.2 reference := by
  obtain ⟨_,g,ref,_,_,value⟩ := book.native_slot_factors_details v a
  refine ⟨fun u => g i u * (g i reference)⁻¹,?_⟩
  intro u
  have first := value i u
  have second := value i reference
  simp only [book.nativeSlotPart_eq_point] at first second
  have refLive := book.nativePointPart_ne_zero v i.1 (a.val i.1) i.2 (ref i)
  have chosenLive := book.nativePointPart_ne_zero v i.1 (a.val i.1) i.2 reference
  have inverse : n.place.A.subtype ((g i reference)⁻¹).val =
      (n.place.A.subtype (g i reference).val)⁻¹ := by
    change ((Units.map n.place.A.subtype (g i reference))⁻¹ : ℂˣ).val = _
    exact Units.val_inv_eq_inv_val _
  simp only [Units.val_mul,map_mul,inverse]
  rw [first,second]
  field_simp [refLive,chosenLive]

private theorem ratio_cast {U : Type} {A : U → Type}
    (z : ∀ i,A i → ℂ) {i j : U} (e : i = j) (u w : A i) :
    z i u / z i w = z j (Equiv.cast (congrArg A e) u) / z j (Equiv.cast (congrArg A e) w) := by
  cases e
  rfl

/-- Two occupied rows with the same sector at this incidence have the
same normalized integral units on the corresponding physical letters. -/
theorem native_point_units_same_sector (v : Fin G.vertices)
    (a a' : Occupied W f v) (i : (W).Positions v)
    (same : a.val i.1 = a'.val i.1) (reference : (W).Row v a.val i) :
    let letter : (W).Row v a.val i ≃ (W).Row v a'.val i :=
      Equiv.cast (congrArg (fun j => ((W).item ⟨v,i.1⟩).L.T j i.2) same)
    ∃ (h : (W).Row v a.val i → n.place.Aˣ) (h' : (W).Row v a'.val i → n.place.Aˣ),
      (∀ u,n.place.A.subtype (h u).val =
        book.nativePointPart v i.1 (a.val i.1) i.2 u /
          book.nativePointPart v i.1 (a.val i.1) i.2 reference) ∧
      (∀ u,n.place.A.subtype (h' u).val =
        book.nativePointPart v i.1 (a'.val i.1) i.2 u /
          book.nativePointPart v i.1 (a'.val i.1) i.2 (letter reference)) ∧
      ∀ u,h u = h' (letter u) := by
  let letter : (W).Row v a.val i ≃ (W).Row v a'.val i :=
    Equiv.cast (congrArg (fun j => ((W).item ⟨v,i.1⟩).L.T j i.2) same)
  obtain ⟨h,hh⟩ := book.native_point_normalized_units v a i reference
  obtain ⟨h',hh'⟩ := book.native_point_normalized_units v a' i (letter reference)
  refine ⟨h,h',hh,hh',?_⟩
  intro u
  apply Units.ext
  apply n.place.A.subtype_injective
  rw [hh u,hh' (letter u)]
  exact ratio_cast (A := fun j => ((W).item ⟨v,i.1⟩).L.T j i.2)
    (fun j => book.nativePointPart v i.1 j i.2) same u reference

end Holant.Oracle.Modular.UniformNormalMenus.NormalBook
