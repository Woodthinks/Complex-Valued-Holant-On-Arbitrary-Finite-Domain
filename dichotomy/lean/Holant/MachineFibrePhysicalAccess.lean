import Holant.MachineFibrePhysicalLayout
import Holant.ListCases

/-! Read the compact solver graph from physical formal-end tests. The
inverse pure incidence is computed using the same local mate as the
forward incidence. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Channel.Filtration.Data.PhysicalLayout
open Oracle Oracle.Book Oracle.Tour Quadratic.Mixed.WeylNetwork
open scoped Classical

variable {X D : Type} [Fintype D] {enc : X → Word} {S : X → Data D} {a : ℕ}
  {G : ∀ x,PhysicalLayout (S x) a}

structure Reads (enc : X → Word) (G : ∀ x,PhysicalLayout (S x) a) : Prop where
  input : InputData enc S
  retained : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (i : ∀ y,Fin ((S (r y)).formalSize a)),
    Computes code (fun y => enc (r y)) → Counts code (fun y => (i y).val) →
    Tests code (fun y => (G (r y)).retained (i y))
  pure : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (i : ∀ y,Fin ((S (r y)).formalSize a)),
    Computes code (fun y => enc (r y)) → Counts code (fun y => (i y).val) →
    Tests code (fun y => (G (r y)).pure (i y))
  degree : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (i : ∀ y,Fin ((S (r y)).formalSize a)),
    Computes code (fun y => enc (r y)) → Counts code (fun y => (i y).val) →
    Counts code (fun y => (G (r y)).degree (i y))
  join : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (s : ∀ y,FormalEnd (S (r y)) a),
    Computes code (fun y => enc (r y)) → Tape code (fun _ => endCode) s →
    Tape code (fun _ => endCode) (fun y => (G (r y)).join (s y))

namespace Reads

variable (h : Reads enc G)
variable {Y : Type} {code : Y → Word} (r : Y → X) (hr : Computes code (fun y => enc (r y)))

include h
include hr in
theorem read : Reads code (fun y => G (r y)) where
  input := h.input.read r hr
  retained t i ht hi := h.retained (r ∘ t) i (hr.read t ht) hi
  pure t i ht hi := h.pure (r ∘ t) i (hr.read t ht) hi
  degree t i ht hi := h.degree (r ∘ t) i (hr.read t ht) hi
  join t s ht hs := h.join (r ∘ t) s (hr.read t ht) hs

theorem registers : Listable enc (fun x => (G x).regBook) := by
  apply Book.list_subset (Book.list_fin (h.input.formal_size a))
  intro Y code r i hr hi
  exact h.retained r i hr hi.finite

theorem pures : Listable enc (fun x => (G x).pureBook) := by
  apply Book.list_subset (Book.list_fin (h.input.formal_size a))
  intro Y code r i hr hi
  exact h.pure r i hr hi.finite

theorem ends : Listable enc (fun x => endBook ((S x).formalSize a)) :=
  list_ends (h.input.formal_size a)

include hr
theorem lead {s : ∀ y,FormalEnd (S (r y)) a} (hs : Tape code (fun _ => endCode) s) :
    Tests code (fun y => (G (r y)).Lead (s y)) := by
  let books := (h.ends.read r hr)
  exact (Book.listed books hs).lt (Book.listed books (h.join r s hr hs))

theorem owner {s : ∀ y,FormalEnd (S (r y)) a} (hs : Tape code (fun _ => endCode) s) :
    Read code (fun y => (S (r y)).nodes) (fun y => (S (r y)).formalOwner (s y)) :=
  Book.first ((h.input.read r hr).formal_end hs).1

theorem reg_at {v : ∀ y,(S (r y)).W} (hv : Read code (fun y => (S (r y)).nodes) v) :
    Listable code (fun y => (G (r y)).registerPorts (v y)) := by
  apply Book.list_subset (h.ends.read r hr)
  intro Z src t s ht hs
  exact (h.retained (r ∘ t) (fun j => (s j).1) (hr.read t ht) hs.fst.finite).and
    (Book.eq (h.owner (r ∘ t) (hr.read t ht) hs) (hv.read t ht))

theorem pairs_at {v : ∀ y,(S (r y)).W} (hv : Read code (fun y => (S (r y)).nodes) v) :
    Listable code (fun y => (G (r y)).purePairs (v y)) := by
  apply Book.list_subset (h.ends.read r hr)
  intro Z src t s ht hs
  exact (h.pure (r ∘ t) (fun j => (s j).1) (hr.read t ht) hs.fst.finite).and
    ((h.lead (r ∘ t) (hr.read t ht) hs).and
      (Book.eq (h.owner (r ∘ t) (hr.read t ht) hs) (hv.read t ht)))

theorem vertexRead {v : ∀ y,Fin (vertexCount (d := S (r y)))} (hv : Counts code (fun y => (v y).val)) :
    Read code (fun y => (S (r y)).nodes) (fun y => vertex (v y)) :=
  Book.at_slot (h.input.nodes.read r hr) v hv

theorem regTipRead {v : ∀ y,Fin (vertexCount (d := S (r y)))}
    {j : ∀ y,Fin ((G (r y)).regArity (v y))} (hv : Counts code (fun y => (v y).val))
    (hj : Counts code (fun y => (j y).val)) : Tape code (fun _ => endCode)
      (fun y => ((G (r y)).regTip (v y) (j y)).val) :=
  Book.at_slot (h.reg_at r hr (h.vertexRead r hr hv)) j hj

theorem pairLeadRead {v : ∀ y,Fin (vertexCount (d := S (r y)))}
    {j : ∀ y,Fin ((G (r y)).pureArity (v y))} (hv : Counts code (fun y => (v y).val))
    (hj : Counts code (fun y => (j y).val)) : Tape code (fun _ => endCode)
      (fun y => ((G (r y)).pairLead (v y) (j y)).val) :=
  Book.at_slot (h.pairs_at r hr (h.vertexRead r hr hv)) j hj

theorem pairEndRead {v : ∀ y,Fin (vertexCount (d := S (r y)))}
    {j : ∀ y,Fin ((G (r y)).pureArity (v y))} {b : Y → Bool}
    (hv : Counts code (fun y => (v y).val)) (hj : Counts code (fun y => (j y).val)) (hb : Tests code b) :
    Tape code (fun _ => endCode) (fun y => (G (r y)).pairEnd (v y) (j y) (b y)) := by
  have head := h.pairLeadRead r hr hv hj
  have tail := h.join r _ hr head
  apply Tape.cases _ (hb.map (· = true))
  · exact (tail.read Subtype.val (.identity _)).cong (fun y => by simp [pairEnd,y.property])
  · exact (head.read Subtype.val (.identity _)).cong (fun y => by simp [pairEnd,y.property])

theorem regAddressRead {v : ∀ y,Fin (vertexCount (d := S (r y)))}
    {j : ∀ y,Fin ((G (r y)).regArity (v y))} (hv : Counts code (fun y => (v y).val))
    (hj : Counts code (fun y => (j y).val)) : Tape code (fun _ => endCode)
      (fun y => (G (r y)).regAddress (v y) (j y)) := by
  have ori := h.regTipRead r hr hv hj
  have wire : Tape code (fun _ => Tape.number) (fun y => ((G (r y)).regAddress (v y) (j y)).1) :=
    Book.listed (h.registers.read r hr) ori.fst
  exact wire.of_pair ori.snd

theorem pureAddressRead {v : ∀ y,Fin (vertexCount (d := S (r y)))}
    {j : ∀ y,Fin ((G (r y)).pureArity (v y))} {b : Y → Bool}
    (hv : Counts code (fun y => (v y).val)) (hj : Counts code (fun y => (j y).val)) (hb : Tests code b) :
    Tape code (fun _ => endCode) (fun y => (G (r y)).pureAddress (v y) (j y) (b y)) := by
  have ori := h.pairEndRead r hr hv hj hb
  have wire : Tape code (fun _ => Tape.number) (fun y => ((G (r y)).pureAddress (v y) (j y) (b y)).1) :=
    Book.listed (h.pures.read r hr) ori.fst
  exact wire.of_pair ori.snd

theorem pureInverseRead (s : ∀ y,End ((G (r y)).pureBook.entries.length))
    (hs : Tape code (fun _ => endCode) s) :
    Counts code (fun y => ((G (r y)).pureWiring.symm (s y)).1.1.val) ∧
    Counts code (fun y => ((G (r y)).pureWiring.symm (s y)).1.2.val) ∧
    Tests code (fun y => ((G (r y)).pureWiring.symm (s y)).2) := by
  let compact (y : Y) := (G (r y)).pureWiring.symm (s y)
  let wire (y : Y) := (G (r y)).pureBook.order.symm (s y).1
  let physical (y : Y) : FormalEnd (S (r y)) a := ((wire y).val,(s y).2)
  have hp : Tape code (fun _ => endCode) physical :=
    (Book.at_slot (h.pures.read r hr) (fun y => (s y).1) hs.fst.finite).of_pair hs.snd
  have exactEnd (y : Y) : (G (r y)).pairEnd (compact y).1.1 (compact y).1.2 (compact y).2 = physical y := by
    have eq := (G (r y)).pureWiring.apply_symm_apply (s y)
    change (G (r y)).pureAddress (compact y).1.1 (compact y).1.2 (compact y).2 = s y at eq
    have h₁ := (G (r y)).pureBook.order.eq_symm_apply.mpr (congrArg Prod.fst eq)
    have h₂ := congrArg Prod.snd eq
    exact Prod.ext (congrArg Subtype.val h₁) h₂
  have side : Tests code (fun y => (compact y).2) := by
    apply ((h.lead r hr hp).not.map (fun p => decide p)).cong
    intro y
    rw [← exactEnd y,(G (r y)).pairEnd_lead]
    cases (compact y).2 <;> simp
  have vertexEq (y : Y) : (S (r y)).formalOwner (physical y) = vertex (compact y).1.1 :=
    (congrArg (S (r y)).formalOwner (exactEnd y).symm).trans ((G (r y)).pairEnd_site _ _ _)
  have node := (h.owner r hr hp).cong vertexEq
  have hn : Counts code (fun y => (compact y).1.1.val) :=
    (Book.listed (h.input.nodes.read r hr) node).cong (fun y => by simp [vertex])
  have hRoot : Tape code (fun _ => endCode) (fun y => ((G (r y)).pairLead (compact y).1.1 (compact y).1.2).val) := by
    apply Tape.cases _ (side.map (· = true))
    · exact ((h.join r _ hr hp).read Subtype.val (.identity _)).cong (fun y => by
        rw [← exactEnd y.val]; simp [pairEnd,y.property,(G (r y.val)).twice])
    · exact (hp.read Subtype.val (.identity _)).cong (fun y => by
        rw [← exactEnd y.val]; simp [pairEnd,y.property])
  have hj : Counts code (fun y => (compact y).1.2.val) :=
    (Book.listed (h.pairs_at r hr node) hRoot).cong (fun y => by simp [pairLead])
  exact ⟨hn,hj,side⟩

variable {K : X → Type} [∀ x,Field (K x)] {e : Oracle.Index K}
  {labels : ∀ x,Fin (G x).regBook.entries.length → Type} [∀ x i,Fintype (labels x i)]
  (packet : ∀ x i,labels x i → Oracle.Chart.Relay.Label (Fin ((G x).regDegree i)) (K x))

omit hr in
theorem access (ops : e.RingOps false (fun _ => True) enc) :
    Fibre.Access enc e (fun x => (G x).skeleton (K x) (labels x) (packet x)) where
  wires := h.registers.count
  gates := h.input.nodes.count
  width r i hr hi := by
    have read := Book.at_slot (h.registers.read r hr) i hi
    exact (h.degree r _ hr read.finite).cong (fun y => (Fintype.card_fin ((G (r y)).regDegree (i y))).symm)
  arity r i hr hi := (h.reg_at r hr (h.vertexRead r hr hi)).count
  endAt r i j hr hi hj :=
    let endRead := h.regAddressRead r hr hi hj
    ⟨endRead.fst.finite,endRead.snd.bool⟩
  length := h.pures.count
  spins r i hr hi := h.degree r _ hr (Book.at_slot (h.pures.read r hr) i hi).finite
  pairs r i hr hi := (h.pairs_at r hr (h.vertexRead r hr hi)).count
  source r j b hr hi hj hb :=
    let endRead := h.pureAddressRead r hr hi hj hb
    ⟨endRead.fst.finite,endRead.snd.bool⟩
  target r s hr hi hs := by
    have num : Tape _ (fun _ => Tape.number) (fun y => (s y).1) := hi
    exact h.pureInverseRead r hr s (num.of_pair (Tape.of_bool hs))
  data r _ _ hr _ _ _ _ := (ops.read r hr).zero

end Reads
end Holant.Channel.Filtration.Data.PhysicalLayout
