import Holant.ClassicalRoutePrefixCatalog
import Holant.ClassicalRouteTrial

/-! The auxiliary coordinates of every residue trial can be interpreted
by one physical catalog. Their cuts use the transported labels of the
complex schedules, so every trial certificate belongs to that same
classical family. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Pauli.Route

open Matrix Channel Cook.Directed ClassicalSum Oracle.Transfer Display
open scoped Classical
attribute [local instance] tupleSort Family.tupleEq Catalog.occupiedTuple sumFintype

variable {C D J σ τ I O K : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [Nonempty D] {G : Bundle C} {S : Set (Gate G D)} {P : σ → Type} [∀ u,Fintype (P u)]
  {Q : τ → Type} [∀ u,Fintype (Q u)]
  [Fintype I] [DecidableEq I] [CommRing O] [Field K] [DecidableEq K] [Fintype K]
  {X Y : J → Type} {b d : ℕ} {n : J → ℕ}
  {A : ∀ j, Oracle.Transfer.Visits (X j) b d ℂ (n j)}
  {B : ∀ j, Oracle.Transfer.Visits (Y j) b d K (n j)}
  {φ : O →+* ℂ} {ρ : O →+* K} {L : ∀ j, Passage S φ ρ (A j) (B j)}
  (M : ∀ j, Menus (L j).cert) (m : ∀ j, (L j).Local) (H : Physical S) (hd : 0 < d)

abbrev PrefixTag (n : J → ℕ) := Σ j, Fin (n j + 2)

abbrev residueLabel (B : ∀ j, Oracle.Transfer.Visits (Y j) b d K (n j)) (p : PrefixTag n) :=
  (B p.1).schedule.Label p.2

abbrev residuePrefixCatalog : Catalog S (residueLabel B) :=
  prefixCatalog M id (fun p => ((m p.1).labels H p.2).symm) H hd

variable (W : Catalog S P) (V : Catalog S Q) (s : I → σ ⊕ τ ⊕ PrefixTag n)

abbrev trialCatalog : Catalog S (Sum.elim P (Sum.elim Q (residueLabel B))) :=
  W.combined (V.combined (residuePrefixCatalog M m H hd))

theorem Checks.withPins {σ I O K Y : Type} {P : σ → Type} [∀ u,Fintype (P u)]
    [Fintype I] [CommRing O] [Field K] {C : Family P} {φ : O →+* ℂ} {ρ : O →+* K}
    {s : I → σ} {T : Oracle.Routing.Test Y} {y : Tuple P s → Y} {z : Tuple P s → T.Tokens}
    (h : Checks C φ ρ s T y z) : Checks C.withPins.family φ ρ s T y z :=
  ⟨C.realizes_in_withPins φ ρ h.first, fun i => C.realizes_in_withPins φ ρ (h.next i),
    C.realizes_in_withPins φ ρ h.last⟩

theorem Checks.extend_coefficients {σ I O K O' K' Y : Type} {P : σ → Type}
    [∀ u,Fintype (P u)] [Fintype I] [CommRing O] [Field K] [CommRing O'] [Field K']
    {C : Family P} (e : O →+* O') (j : K →+* K') (φ : O' →+* ℂ)
    (ρ : O →+* K) (ρ' : O' →+* K') (hmap : ∀ u, ρ' (e u) = j (ρ u))
    {s : I → σ} {T : Oracle.Routing.Test Y} {y : Tuple P s → Y} {z : Tuple P s → T.Tokens}
    (h : Checks C (φ.comp e) ρ s T y z) : Checks C φ ρ' s T y z := by
  have extend {p : Set (Tuple P s)} (w : (C.integral (φ.comp e)).Realizes ρ s p) :
      (C.integral φ).Realizes ρ' s p := by
    obtain ⟨f,hf,hr⟩ := w
    refine ⟨e ∘ f,hf,fun x => ?_⟩
    change ρ' (e (f x)) = _
    rw [hmap, hr]
    split <;> simp
  exact ⟨extend h.first,fun i => extend (h.next i),extend h.last⟩

theorem checks_from_reads (j : J) (closed : (L j).Closed)
    (x : Tuple (Sum.elim P (Sum.elim Q (residueLabel B))) s → X j)
    (y : Tuple (Sum.elim P (Sum.elim Q (residueLabel B))) s → Y j)
    (atPrefix : Fin (n j + 2) → I) (located : ∀ i, s (atPrefix i) = .inr (.inr ⟨j,i⟩))
    (start : let R := trialCatalog M m H hd W V
      Reads S (R.place s) (R.sectors s) (M j).start.P (M j).start.E (fun a => (M j).start.take (x a)))
    (visit : ∀ i, let R := trialCatalog M m H hd W V
      Reads S (R.place s) (R.sectors s) ((M j).visit i).P ((M j).visit i).E
        (fun a => ((M j).visit i).take (x a)))
    (hx : ∀ a, (A j).schedule.available (x a)) (hy : ∀ a, (B j).schedule.available (y a))
    (hk : ∀ a, Option.Rel (L j).initial ((A j).enter (x a)) ((B j).enter (y a)))
    (ht : ∀ a i, Option.Rel ((L j).localRel i) ((A j).action i (x a)) ((B j).action i (y a))) :
    let z (a : Tuple (Sum.elim P (Sum.elim Q (residueLabel B))) s) : (B j).schedule.run.test.Tokens :=
      fun i => cast (congrArg (Sum.elim P (Sum.elim Q (residueLabel B))) (located i)) (a (atPrefix i))
    Checks ((trialCatalog M m H hd W V).family H) φ ρ s (B j).schedule.run.test y z := by
  intro z
  refine certified (M := M j) H (m j) closed x y z ⟨start,visit,?_⟩ hx hy hk ht
  intro i
  exact (trialCatalog M m H hd W V).watch_as H s (atPrefix i) (.inr (.inr ⟨j,i⟩)) (located i)

end Holant.Pauli.Route
