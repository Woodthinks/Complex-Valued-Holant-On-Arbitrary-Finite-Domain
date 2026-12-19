import Holant.MachineRouteIncidences
import Holant.MachineRegisterFibreRead
import Holant.ListSubset

/-! Dense solver numbers inherited from the physical wire and vertex books.
A pure pair is listed once, at the smaller of its two formal ends. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration.Data
open Oracle Oracle.Book Oracle.Tour Quadratic.Mixed Quadratic.Mixed.WeylNetwork
open scoped Classical

def endBook (n : ℕ) : Book (End n) := Book.prod (Book.fin n) {
  name := Tape.bit
  inj := fun _ _ h => (List.cons.inj h).1
  entries := [false,true]
  nodup := by decide
  complete := by decide }

theorem list_ends {X : Type} {enc : X → Word} {n : X → ℕ} (h : Counts enc n) :
    Listable enc (fun x => endBook (n x)) :=
  Book.list_prod (Book.list_fin h) (Builds.const _ _)

theorem endBook_name {n : ℕ} (s : End n) : (endBook n).name s = endCode s := rfl

variable {D : Type} {d : Data D} {a : ℕ}

abbrev FormalEnd (d : Data D) (a : ℕ) := End (d.formalSize a)

def formalOwner (d : Data D) {a : ℕ} (s : FormalEnd d a) : d.W := (d.formalIncidence s).1

structure PhysicalLayout (d : Data D) (a : ℕ) where
  retained : Fin (d.formalSize a) → Prop
  pure : Fin (d.formalSize a) → Prop
  disjoint : ∀ i, retained i → ¬pure i
  degree : Fin (d.formalSize a) → ℕ
  retained_pos : ∀ i, retained i → 0 < degree i
  join : FormalEnd d a → FormalEnd d a
  twice : ∀ s, join (join s) = s
  distinct : ∀ s, pure s.1 → join s ≠ s
  partner : ∀ s, pure s.1 → pure (join s).1
  site : ∀ s, pure s.1 → d.formalOwner (join s) = d.formalOwner s

namespace PhysicalLayout

variable (G : PhysicalLayout d a)

abbrev Reg := {i // G.retained i}
abbrev Pure := {i // G.pure i}
def regBook : Book G.Reg := (Book.fin _).subset G.retained
def pureBook : Book G.Pure := (Book.fin _).subset G.pure

def Lead (s : FormalEnd d a) : Prop :=
  (endBook _).order s < (endBook _).order (G.join s)

theorem lead_join (s : FormalEnd d a) (h : G.pure s.1) : G.Lead (G.join s) ↔ ¬G.Lead s := by
  unfold Lead
  rw [G.twice]
  have ne := (endBook _).order.injective.ne (G.distinct s h)
  exact lt_iff_le_and_ne.trans (by rw [not_lt]; exact and_iff_left ne)

abbrev RegisterAt (v : d.W) := {s : FormalEnd d a // G.retained s.1 ∧ d.formalOwner s = v}
abbrev PairAt (v : d.W) := {s : FormalEnd d a // G.pure s.1 ∧ G.Lead s ∧ d.formalOwner s = v}
def registerPorts (v : d.W) : Book (G.RegisterAt v) := (endBook _).subset _
def purePairs (v : d.W) : Book (G.PairAt v) := (endBook _).subset _

abbrev vertexCount := d.nodes.entries.length
abbrev vertex (v : Fin (vertexCount (d := d))) := d.nodes.order.symm v
abbrev regArity (v : Fin (vertexCount (d := d))) := (G.registerPorts (vertex v)).entries.length
abbrev pureArity (v : Fin (vertexCount (d := d))) := (G.purePairs (vertex v)).entries.length

def regTip (v : Fin (vertexCount (d := d))) (j : Fin (G.regArity v)) : G.RegisterAt (vertex v) :=
  (G.registerPorts (vertex v)).order.symm j

def pairLead (v : Fin (vertexCount (d := d))) (j : Fin (G.pureArity v)) : G.PairAt (vertex v) :=
  (G.purePairs (vertex v)).order.symm j

def pairEnd (v : Fin (vertexCount (d := d))) (j : Fin (G.pureArity v)) (b : Bool) : FormalEnd d a :=
  if b then G.join (G.pairLead v j).val else (G.pairLead v j).val

theorem pairEnd_pure (v : Fin (vertexCount (d := d))) (j : Fin (G.pureArity v)) (b : Bool) :
    G.pure (G.pairEnd v j b).1 := by
  cases b
  · exact (G.pairLead v j).property.1
  · exact G.partner _ (G.pairLead v j).property.1

theorem pairEnd_site (v : Fin (vertexCount (d := d))) (j : Fin (G.pureArity v)) (b : Bool) :
    d.formalOwner (G.pairEnd v j b) = vertex v := by
  cases b
  · exact (G.pairLead v j).property.2.2
  · exact (G.site _ (G.pairLead v j).property.1).trans (G.pairLead v j).property.2.2

theorem pairEnd_lead (v : Fin (vertexCount (d := d))) (j : Fin (G.pureArity v)) (b : Bool) :
    G.Lead (G.pairEnd v j b) ↔ b = false := by
  cases b
  · simp only [pairEnd,Bool.false_eq_true,ite_false]
    exact iff_of_true (G.pairLead v j).property.2.1 trivial
  · change G.Lead (G.join (G.pairLead v j).val) ↔ true = false
    rw [G.lead_join _ (G.pairLead v j).property.1]
    simp [(G.pairLead v j).property.2.1]

def regAddress (v : Fin (vertexCount (d := d))) (j : Fin (G.regArity v)) :
    Fin G.regBook.entries.length × Bool :=
  (G.regBook.order ⟨(G.regTip v j).val.1,(G.regTip v j).property.1⟩,(G.regTip v j).val.2)

def pureAddress (v : Fin (vertexCount (d := d))) (j : Fin (G.pureArity v)) (b : Bool) :
    End G.pureBook.entries.length :=
  (G.pureBook.order ⟨(G.pairEnd v j b).1,G.pairEnd_pure v j b⟩,(G.pairEnd v j b).2)

private theorem regAddress_bijective : Function.Bijective (fun q : Σ v, Fin (G.regArity v) =>
    G.regAddress q.1 q.2) := by
  constructor
  · rintro ⟨v,i⟩ ⟨w,j⟩ eq
    have h₁ := G.regBook.order.injective (congrArg Prod.fst eq)
    have h₂ := congrArg Prod.snd eq
    have ht : (G.regTip v i).val = (G.regTip w j).val := Prod.ext (congrArg Subtype.val h₁)
      h₂
    have h : v = w := d.nodes.order.symm.injective ((G.regTip v i).property.2.symm.trans
      ((congrArg d.formalOwner ht).trans (G.regTip w j).property.2))
    subst w
    exact congrArg (Sigma.mk v) ((G.registerPorts (vertex v)).order.symm.injective (Subtype.ext ht))
  · rintro ⟨i,b⟩
    let e := G.regBook.order.symm i
    let s : FormalEnd d a := (e.val,b)
    let v := d.nodes.order (d.formalOwner s)
    let j := (G.registerPorts (vertex v)).order ⟨s,e.property,(d.nodes.order.symm_apply_apply _).symm⟩
    refine ⟨⟨v,j⟩,?_⟩
    simp only [regAddress,regTip,j,Equiv.symm_apply_apply,s,e]
    exact Prod.ext (G.regBook.order.apply_symm_apply i) rfl

private theorem pureAddress_bijective : Function.Bijective
    (fun q : (Σ v,Fin (G.pureArity v)) × Bool => G.pureAddress q.1.1 q.1.2 q.2) := by
  constructor
  · rintro ⟨⟨v,i⟩,b⟩ ⟨⟨w,j⟩,c⟩ eq
    have h₁ := G.pureBook.order.injective (congrArg Prod.fst eq)
    have h₂ := congrArg Prod.snd eq
    have ht : G.pairEnd v i b = G.pairEnd w j c := Prod.ext (congrArg Subtype.val h₁)
      h₂
    have h : v = w := d.nodes.order.symm.injective ((G.pairEnd_site v i b).symm.trans
      ((congrArg d.formalOwner ht).trans (G.pairEnd_site w j c)))
    subst w
    have bc : b = c := by
      have same := (G.pairEnd_lead v i b).symm.trans ((Iff.of_eq (congrArg G.Lead ht)).trans
        (G.pairEnd_lead v j c))
      cases b <;> cases c <;> simp_all
    subst c
    have roots : (G.pairLead v i).val = (G.pairLead v j).val := by
      cases b
      · exact ht
      · exact (G.twice _).symm.trans ((congrArg G.join ht).trans (G.twice _))
    exact Prod.ext (congrArg (Sigma.mk v) ((G.purePairs (vertex v)).order.symm.injective
      (Subtype.ext roots))) rfl
  · rintro ⟨i,b⟩
    let e := G.pureBook.order.symm i
    let s : FormalEnd d a := (e.val,b)
    let v := d.nodes.order (d.formalOwner s)
    have hv : d.formalOwner s = vertex v := (d.nodes.order.symm_apply_apply _).symm
    by_cases lead : G.Lead s
    · let j := (G.purePairs (vertex v)).order ⟨s,e.property,lead,hv⟩
      refine ⟨(⟨v,j⟩,false),?_⟩
      simp only [pureAddress,pairEnd,Bool.false_eq_true,ite_false,pairLead,j,
        Equiv.symm_apply_apply,s,e]
      exact Prod.ext (G.pureBook.order.apply_symm_apply i) rfl
    · have head : G.Lead (G.join s) := (G.lead_join s e.property).mpr lead
      let j := (G.purePairs (vertex v)).order ⟨G.join s,G.partner s e.property,head,
        (G.site s e.property).trans hv⟩
      refine ⟨(⟨v,j⟩,true),?_⟩
      simp only [pureAddress,pairEnd,ite_true,pairLead,j,Equiv.symm_apply_apply,
        G.twice,s,e]
      exact Prod.ext (G.pureBook.order.apply_symm_apply i) rfl

def registerWiring : Quadratic.Mixed.Wiring G.regArity G.regBook.entries.length :=
  (Equiv.ofBijective _ G.regAddress_bijective).trans (Equiv.sigmaEquivProd _ _).symm

def pureWiring : ((Σ v, Fin (G.pureArity v)) × Bool) ≃ End G.pureBook.entries.length :=
  Equiv.ofBijective _ G.pureAddress_bijective

def regDegree (i : Fin G.regBook.entries.length) := G.degree (G.regBook.order.symm i).val
def pureDegree (i : Fin G.pureBook.entries.length) := G.degree (G.pureBook.order.symm i).val

def skeleton (K : Type) [Field K] (labels : Fin G.regBook.entries.length → Type)
    [∀ i, Fintype (labels i)]
    (packet : ∀ i, labels i → Oracle.Chart.Relay.Label (Fin (G.regDegree i)) K) : Fibre K where
  reg := {
    v := vertexCount (d := d)
    n := G.regBook.entries.length
    r := G.regArity
    p := G.registerWiring
    D := fun i => Fin (G.regDegree i)
    I := labels
    dn := fun i => ⟨⟨0,G.retained_pos _ (G.regBook.order.symm i).property⟩⟩
    Q := packet
    f := fun _ _ => 0
    g := fun _ _ => 0
    scale := fun _ => 1 }
  n := G.pureBook.entries.length
  w := G.pureDegree
  m := G.pureArity
  ports := G.pureWiring
  data := fun _ _ _ _ => 0

end PhysicalLayout
end Holant.Channel.Filtration.Data
