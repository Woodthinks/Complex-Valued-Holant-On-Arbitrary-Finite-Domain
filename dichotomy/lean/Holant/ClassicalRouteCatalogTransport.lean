import Holant.ClassicalCatalogRelabel
import Holant.ClassicalRoutePanelChecks
import Holant.MachineRoutePanel

/-! Transport physical, registered-line and prefix witnesses into the same
pinned catalogue, with one sort for every coordinate of the route panel. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace Holant.Pauli.Display.Catalog
open ClassicalSum Cook.Directed
open scoped Classical
attribute [local instance] tupleSort Family.tupleEq Route.sumFintype

variable {C D σ τ I : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)} {L : σ → Type} {M : τ → Type}
  [∀ s,Fintype (L s)] [∀ s,Fintype (M s)] [Fintype I]
  (W : Catalog S L) (V : Catalog S M) (H : Physical S)

theorem left_pinned {s : I → σ} {f : Tuple L s → ℂ} (h : (W.family H).Pinned s f) :
    ((W.combined V).family H).Pinned (Sum.inl ∘ s) f := by
  obtain ⟨J,_,t,y,g,hg,eq⟩ := h
  let C := (W.combined V).family H
  let f' (z : Tuple (Sum.elim L M) (Sum.elim (Sum.inl ∘ s) (Sum.inl ∘ t))) :=
    ClassicalSum.pair (s := s) (t := t) (fun i => z (.inl i)) (fun i => z (.inr i))
  refine ⟨J,inferInstance,Sum.inl ∘ t,y,g ∘ f',C.toTables.wired (W.left_envelope V H hg) id f'
    (fun i => by cases i <;> rfl) (fun _ i => by cases i <;> rfl),?_⟩
  exact eq

theorem right_pinned {s : I → τ} {f : Tuple M s → ℂ} (h : (V.family H).Pinned s f) :
    ((W.combined V).family H).Pinned (Sum.inr ∘ s) f := by
  obtain ⟨J,_,t,y,g,hg,eq⟩ := h
  let C := (W.combined V).family H
  let f' (z : Tuple (Sum.elim L M) (Sum.elim (Sum.inr ∘ s) (Sum.inr ∘ t))) :=
    ClassicalSum.pair (s := s) (t := t) (fun i => z (.inl i)) (fun i => z (.inr i))
  refine ⟨J,inferInstance,Sum.inr ∘ t,y,g ∘ f',C.toTables.wired (W.right_envelope V H hg) id f'
    (fun i => by cases i <;> rfl) (fun _ i => by cases i <;> rfl),?_⟩
  exact eq

theorem left_pinned_has {s : I → σ} {f : Tuple L s → ℂ}
    (h : (W.family H).withPins.family.has s f) : ((W.combined V).family H).withPins.family.has (Sum.inl ∘ s) f :=
  Interpolation.cone_precompose id (fun _ hg => W.left_pinned V H (s := s) hg) h

theorem right_pinned_has {s : I → τ} {f : Tuple M s → ℂ}
    (h : (V.family H).withPins.family.has s f) : ((W.combined V).family H).withPins.family.has (Sum.inr ∘ s) f :=
  Interpolation.cone_precompose id (fun _ hg => W.right_pinned V H (s := s) hg) h

theorem left_pinned_residue {A K : Type} [CommRing A] [Field K] (φ : A →+* ℂ) (ρ : A →+* K)
    {s : I → σ} {f : Tuple L s → K} (h : (W.family H).withPins.family.residue φ ρ s f) :
    ((W.combined V).family H).withPins.family.residue φ ρ (Sum.inl ∘ s) f := by
  obtain ⟨g,hg,eq⟩ := h
  exact ⟨g,W.left_pinned_has V H hg,eq⟩

theorem right_pinned_residue {A K : Type} [CommRing A] [Field K] (φ : A →+* ℂ) (ρ : A →+* K)
    {s : I → τ} {f : Tuple M s → K} (h : (V.family H).withPins.family.residue φ ρ s f) :
    ((W.combined V).family H).withPins.family.residue φ ρ (Sum.inr ∘ s) f := by
  obtain ⟨g,hg,eq⟩ := h
  exact ⟨g,W.right_pinned_has V H hg,eq⟩

variable (place : τ → σ) (name : ∀ t,M t ≃ L (place t))

theorem relabel_pinned_has {s : I → τ} {f : Tuple L (place ∘ s) → ℂ}
    (onto : Function.Surjective place) (h : (W.family H).withPins.family.has (place ∘ s) f) :
    ((W.relabel place name).family H).withPins.family.has s (f ∘ tupleRelabel place name s) := by
  apply Interpolation.cone_precompose (tupleRelabel place name s) _ h
  intro g hg
  obtain ⟨J,_,t,y,F,hF,hg⟩ := hg
  choose t' ht' using fun i => onto (t i)
  have ht : t = place ∘ t' := (funext ht').symm
  subst t
  let s' := Sum.elim s t'
  let separate (x : Tuple L (place ∘ s')) :=
    ClassicalSum.pair (s := place ∘ s) (t := place ∘ t') (fun i => x (.inl i)) (fun i => x (.inr i))
  have pulled := (W.family H).toTables.wired hF id separate (fun i => by cases i <;> rfl)
    (fun _ i => by cases i <;> rfl)
  let y' := (tupleRelabel place name t').symm y
  refine ⟨J,inferInstance,t',y',(F ∘ separate) ∘ tupleRelabel place name s',W.relabel_family place name H pulled,?_⟩
  intro x
  rw [Function.comp_apply,hg]
  apply congrArg F
  funext i
  cases i with
  | inl i => rfl
  | inr i => exact congrFun ((tupleRelabel place name t').apply_symm_apply y) i |>.symm

theorem relabel_pinned_residue {A K : Type} [CommRing A] [Field K] (φ : A →+* ℂ) (ρ : A →+* K)
    {s : I → τ} {f : Tuple L (place ∘ s) → K} (onto : Function.Surjective place)
    (h : (W.family H).withPins.family.residue φ ρ (place ∘ s) f) :
    ((W.relabel place name).family H).withPins.family.residue φ ρ s (f ∘ tupleRelabel place name s) := by
  obtain ⟨g,hg,eq⟩ := h
  refine ⟨g ∘ tupleRelabel place name s,?_,congrArg (fun F => F ∘ tupleRelabel place name s) eq⟩
  change ((W.relabel place name).family H).withPins.family.has s ((φ ∘ g) ∘ tupleRelabel place name s)
  exact W.relabel_pinned_has H place name (s := s) (f := φ ∘ g) onto hg

theorem relabel_pinned_realizes {A K : Type} [CommRing A] [Field K] (φ : A →+* ℂ) (ρ : A →+* K)
    {s : I → τ} {T : Set (Tuple L (place ∘ s))} (onto : Function.Surjective place)
    (h : ((W.family H).withPins.family.integral φ).Realizes ρ (place ∘ s) T) :
    (((W.relabel place name).family H).withPins.family.integral φ).Realizes ρ s
      ((tupleRelabel place name s) ⁻¹' T) := by
  obtain ⟨g,hg,he⟩ := h
  refine ⟨g ∘ tupleRelabel place name s,?_,fun a => he (tupleRelabel place name s a)⟩
  change ((W.relabel place name).family H).withPins.family.has s ((φ ∘ g) ∘ tupleRelabel place name s)
  exact W.relabel_pinned_has H place name (s := s) (f := φ ∘ g) onto hg

end Holant.Pauli.Display.Catalog

namespace Holant.Oracle.Routing.Panel
open Pauli Pauli.Display Pauli.Display.Catalog ClassicalSum Cook.Directed
open scoped Classical
attribute [local instance] tupleSort Family.tupleEq Pauli.Route.sumFintype

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)} {w : ℕ} (P : Panel w)

abbrev physicalLetters (i : P.inputs.I) := P.D (.inl i)
abbrev lineLetters (i : P.lines.I) := P.D (.inr (.inl i))
abbrev prefixLetters (i : P.batch.Slot) := P.D (.inr (.inr i))

abbrev ThreeLetters := Sum.elim P.physicalLetters (Sum.elim P.lineLetters P.prefixLetters)

def ofThree (i : P.Tag) : P.D i ≃ P.ThreeLetters i := by
  rcases i with i | i | i <;> exact Equiv.refl _

variable (U : Catalog S P.physicalLetters) (V : Catalog S P.lineLetters) (W : Catalog S P.prefixLetters)

abbrev threeCatalog : Catalog S P.ThreeLetters := U.combined (V.combined W)

def sharedCatalog : Catalog S P.D := (P.threeCatalog U V W).relabel id P.ofThree

abbrev sharedFamily (H : Pauli.Physical S) := ((P.sharedCatalog U V W).family H).withPins.family

variable (H : Pauli.Physical S) {A K : Type} [CommRing A] [Field K] (φ : A →+* ℂ) (ρ : A →+* K)

theorem physical_residue {f : P.choice → K}
    (h : (U.family H).withPins.family.residue φ ρ id f) :
    (P.sharedFamily U V W H).residue φ ρ (Layout.sorts P.U.sort P.V.sort P.W.sort)
      (fun y => f (Layout.physical y)) := by
  have joint := U.left_pinned_residue (V.combined W) H φ ρ h
  have full := (P.threeCatalog U V W).relabel_pinned_residue H id P.ofThree φ ρ Function.surjective_id joint
  obtain ⟨g,hg,he⟩ := full
  refine ⟨g ∘ Layout.physical,?_ ,?_⟩
  · exact ((P.sharedFamily U V W H).integral φ).wired hg Sum.inl Layout.physical
      (fun _ => rfl) (fun _ _ => HEq.rfl)
  · exact congrArg (fun F => F ∘ Layout.physical) he

theorem from_three_residue {J : Type} [Fintype J] (k : J → P.Tag)
    {f : Tuple P.ThreeLetters k → K}
    (h : ((P.threeCatalog U V W).family H).withPins.family.residue φ ρ k f) :
    (P.sharedFamily U V W H).residue φ ρ k (f ∘ tupleRelabel id P.ofThree k) :=
  (P.threeCatalog U V W).relabel_pinned_residue H id P.ofThree φ ρ Function.surjective_id h

theorem from_three_realizes {J : Type} [Fintype J] (k : J → P.Tag)
    {T : Set (Tuple P.ThreeLetters k)}
    (h : (((P.threeCatalog U V W).family H).withPins.family.integral φ).Realizes ρ k T) :
    ((P.sharedFamily U V W H).integral φ).Realizes ρ k ((tupleRelabel id P.ofThree k) ⁻¹' T) :=
  (P.threeCatalog U V W).relabel_pinned_realizes H id P.ofThree φ ρ Function.surjective_id h

def firstTwo (y : P.row) : Tuple P.D (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl) : P.inputs.I ⊕ P.lines.I → P.Tag) := by
  intro i
  cases i with
  | inl i => exact y (.inl i)
  | inr i => exact y (.inr (.inl i))

theorem physical_line_residue
    {f : Tuple P.ThreeLetters (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)) → K}
    (h : ((P.threeCatalog U V W).family H).withPins.family.residue φ ρ
      (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)) f) :
    (P.sharedFamily U V W H).residue φ ρ (Layout.sorts P.U.sort P.V.sort P.W.sort)
      (fun y => f (tupleRelabel id P.ofThree (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl))
        (P.firstTwo y))) := by
  let two : P.inputs.I ⊕ P.lines.I → P.Tag := Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)
  have full := P.from_three_residue U V W H φ ρ two h
  obtain ⟨g,hg,he⟩ := full
  let pull := P.firstTwo
  refine ⟨g ∘ pull,?_ ,?_⟩
  · exact ((P.sharedFamily U V W H).integral φ).wired hg two pull
      (fun i => by cases i <;> rfl) (fun _ i => by cases i <;> rfl)
  · exact congrArg (fun F => F ∘ pull) he

end Holant.Oracle.Routing.Panel
