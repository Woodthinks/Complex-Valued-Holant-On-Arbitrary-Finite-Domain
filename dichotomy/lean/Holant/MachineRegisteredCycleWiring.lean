import Holant.MachineRegisteredCycleFactor
import Holant.MachineCyclePath

/-! A registered candidate cycle cuts both ends of exactly its own wires.
Local column factors therefore give a trace divisor of the registered
network contraction over the same field. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Transfer.RegisteredCycle
open scoped Classical

variable {V E A K : Type} {I : V → Type} {m : ℕ}
  (pin : (Σ v, I v) ↪ E × Bool) (place : Fin (m+1) → E × Bool)
  (distinct : Function.Injective (Prod.fst ∘ place)) (site : Fin (m+1) → V)
  (tip : ∀ j, Bool → I (site j))

def cycleEnd (j : Fin (m+1) × Bool) : E × Bool :=
  if j.2 then ((place (finRotate _ j.1)).1, !(place (finRotate _ j.1)).2) else place j.1

include distinct in
theorem cycleEnd_injective : Function.Injective (cycleEnd place) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  have e := congrArg Prod.fst h
  cases b <;> cases c
  · exact Prod.ext (distinct e) rfl
  · have t : i = finRotate _ j := distinct e
    subst i
    have e := congrArg Prod.snd h
    simp [cycleEnd] at e
  · have t : finRotate _ i = j := distinct e
    subst j
    have e := congrArg Prod.snd h
    simp [cycleEnd] at e
  · exact Prod.ext ((finRotate _).injective (distinct e)) rfl

variable (read : ∀ j b, pin ⟨site j,tip j b⟩ = cycleEnd place (j,b))

def siteTip (v : V) (q : {j // site j = v} × Bool) : I v :=
  cast (congrArg I q.1.property) (tip q.1.val q.2)

include read in
theorem siteTip_read (v : V) (q : {j // site j = v} × Bool) :
    pin ⟨v,siteTip site tip v q⟩ = cycleEnd place (q.1.val,q.2) := by
  obtain ⟨⟨j,h⟩,b⟩ := q
  cases h
  exact read j b

def siteEnds (v : V) : {j // site j = v} × Bool ↪ I v :=
  ⟨siteTip site tip v,by
    intro x y h
    have hp := congrArg (fun q => pin ⟨v,q⟩) h
    rw [siteTip_read pin place site tip read,siteTip_read pin place site tip read] at hp
    have hd := cycleEnd_injective place distinct hp
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hd))
      (congrArg (fun q : Fin (m+1) × Bool => q.2) hd)⟩

def cycleWire : Fin (m+1) ↪ E := ⟨Prod.fst ∘ place,distinct⟩

theorem other_wire (v : V) (j : Remaining (siteEnds pin place distinct site tip read v)) :
    (pin ⟨v,j.val⟩).1 ∉ Set.range (cycleWire place distinct) := by
  rintro ⟨i,hi⟩
  obtain ⟨k,hk⟩ : ∃ k : Fin (m+1) × Bool, cycleEnd place k = pin ⟨v,j.val⟩ := by
    by_cases hb : (place i).2 = (pin ⟨v,j.val⟩).2
    · exact ⟨(i,false),Prod.ext hi hb⟩
    · let k := (finRotate (m+1)).symm i
      have he : finRotate (m+1) k = i := (finRotate (m+1)).apply_symm_apply i
      refine ⟨(k,true),?_⟩
      change ((place (finRotate _ k)).1, !(place (finRotate _ k)).2) = _
      rw [he]
      exact Prod.ext hi (by
        cases t : (place i).2 <;> cases u : (pin ⟨v,j.val⟩).2 <;> simp [t,u] at hb ⊢)
  have he := pin.injective ((read k.1 k.2).trans hk)
  have hs : site k.1 = v := congrArg Sigma.fst he
  apply j.property
  refine ⟨(⟨k.1,hs⟩,k.2),?_⟩
  have he : (⟨v,siteTip site tip v (⟨k.1,hs⟩,k.2)⟩ : Σ v,I v) = ⟨v,j.val⟩ :=
    pin.injective ((siteTip_read pin place site tip read v (⟨k.1,hs⟩,k.2)).trans hk)
  exact eq_of_heq (Sigma.mk.inj he).2

variable [Fintype V] [Fintype E] [DecidableEq E] [Fintype A] [DecidableEq A] [Field K]

theorem trace_ne_zero_of_cuts (row : ∀ v, (I v → A) → K)
    (M : Fin (m+1) → Matrix A A K)
    (cut : ∀ v (j : {i // site i = v}),
      PairCut (siteEnds pin place distinct site tip read v) (row v) (M j.val) j)
    (live : ∀ i, ∃ a b, M i a b ≠ 0)
    (nonzero : (∑ x : E → A, ∏ v, row v (fun i => x (pin ⟨v,i⟩).1)) ≠ 0) :
    (List.ofFn M).prod.trace ≠ 0 := by
  choose g hg using fun v => simultaneous (siteEnds pin place distinct site tip read v) (row v)
    (M ∘ Subtype.val) (cut v) (fun i => live i.val)
  let rest (v : V) (x : OtherWire (cycleWire place distinct) → A) :=
    g v (fun i => x ⟨(pin ⟨v,i.val⟩).1,other_wire pin place distinct site tip read v i⟩)
  refine trace_ne_zero (cycleWire place distinct) site (fun v x => row v (fun i => x (pin ⟨v,i⟩).1))
    rest M (fun x v => ?_) nonzero
  rw [hg v (fun i => x (pin ⟨v,i⟩).1)]
  apply congrArg (_ * ·)
  refine Finset.prod_congr rfl fun j _ => ?_
  change M j.val (x (pin ⟨v,siteTip site tip v (j,false)⟩).1)
    (x (pin ⟨v,siteTip site tip v (j,true)⟩).1) = _
  rw [siteTip_read pin place site tip read,siteTip_read pin place site tip read]
  rfl

theorem _root_.Holant.Oracle.Tour.Path.wires_injective {n : ℕ} {p : Tour.Path n}
    {P : Tour.Pairing n} (hp : p.Proper) (hm : p.Follows P) :
    Function.Injective (Prod.fst ∘ p.position) := by
  obtain ⟨j,rfl⟩ := P.tracks hp hm
  intro i k h
  change (P.lead (Tour.flatten P.cycleMap ⟨j,i⟩)).1 =
    (P.lead (Tour.flatten P.cycleMap ⟨j,k⟩)).1 at h
  rw [P.lead_fst,P.lead_fst] at h
  exact eq_of_heq (Sigma.mk.inj ((Tour.flatten P.cycleMap).injective h)).2

end Holant.Oracle.Transfer.RegisteredCycle
