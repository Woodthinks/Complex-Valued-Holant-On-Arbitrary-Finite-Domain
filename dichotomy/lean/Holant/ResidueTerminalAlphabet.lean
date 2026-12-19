import Holant.MachineRouteIncidences
import Holant.MachineRouteLabels
import Holant.MachineTerminalSectorFrames

/-! The physical variables are the input wires. Reading their letters
means enumerating the nonzero terminal projectors in tape order. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration.Data.TerminalAlphabet
open Oracle Oracle.Book Oracle.Chart ClassicalSum Matrix
open scoped Classical

variable {X D : Type} [Fintype D] {enc : X → Word} {S : X → Data D}
  {L : X → Type} [∀ x, Field (L x)] {e : Oracle.Index L} {n w : ℕ}
  (P : ∀ a : HeadRequest S,Fin n → Matrix D D (L a.1))

def labels (a : HeadRequest S) : List (Fin n) :=
  (List.finRange n).filter (fun i => decide (P a i ≠ 0))

theorem mem_labels (a : HeadRequest S) (j : Fin n) : j ∈ labels P a ↔ P a j ≠ 0 := by
  simp [labels]

theorem labels_bound (a : HeadRequest S) : (labels P a).length ≤ n := by
  simpa only [labels,List.length_finRange] using
    List.length_filter_le (fun i : Fin n => decide (P a i ≠ 0)) (List.finRange n)

def sort (h : n ≤ w) (x : X) : Oracle.Sorted (Routing.Alphabet w) where
  I := (S x).C
  finite := inferInstance
  eq := Classical.decEq _
  sort a := ⟨(labels P ⟨x,a⟩).length,(labels_bound P ⟨x,a⟩).trans_lt (Nat.lt_succ_of_le h)⟩
  L := {
    indices := (S x).wires.entries
    complete := (S x).wires.complete
    values := fun a => List.finRange (labels P ⟨x,a⟩).length
    full := fun _ _ => List.mem_finRange _ }
  name := (S x).wires.name
  letter _ := Tape.number
  unique := (S x).wires.inj
  distinct _ := Tape.number_unique

def select (a : HeadRequest S) : Fin (labels P a).length ↪ Fin n where
  toFun := (labels P a).get
  inj' := List.nodup_iff_injective_get.mp (List.nodup_finRange _ |>.filter _)

theorem select_live (a : HeadRequest S) (i : Fin (labels P a).length) :
    P a (select P a i) ≠ 0 :=
  (mem_labels P a _).mp (List.get_mem _ _)

def selected {h : n ≤ w} (x : X) :
    ClassicalSum.Tuple (Routing.Alphabet w) (sort P h x).sort ↪ ((S x).C → Fin n) where
  toFun q a := select P ⟨x,a⟩ (q a)
  inj' := fun _ _ eq => funext fun a => (select P ⟨x,a⟩).injective (congrFun eq a)

theorem selected_covers {h : n ≤ w} (x : X) (q : (S x).C → Fin n)
    (live : ∀ a,P ⟨x,a⟩ (q a) ≠ 0) : q ∈ Set.range (selected P (h := h) x) := by
  choose j hj using fun a => List.mem_iff_get.mp ((mem_labels P ⟨x,a⟩ (q a)).mpr (live a))
  exact ⟨j,funext hj⟩

variable (data : InputData enc S)
  (ops : e.RingOps false (fun _ => True) enc)
  (entries : ∀ j,MatRead ((wireIndex S).inspect enc) (e.pull Sigma.fst) (fun a => P a j))

include ops entries in
theorem read_labels :
    Tape ((wireIndex S).inspect enc) (fun _ => Tape.array (Tape.number (n := n))) (labels P) := by
  apply (Tape.range (.const _ n)).filter
  intro Y code r j hr hj
  have read := (ops.read Sigma.fst (wireIndex S).origin).read r hr
  have test (i : Fin n) : Tests code (fun y => j y = i) :=
    (hj.finite.eq (.const _ i.val)).iff (fun _ => Fin.ext_iff.symm)
  have all : Tests code (fun y => ∀ i, j y = i → P (r y) i ≠ 0) :=
    Known.all fun i => (test i).imp
      ((((entries i).read r hr).eq (MatRead.zero read D D)).not)
  exact (all.iff (fun y => ⟨fun h => h _ rfl,fun h i eq => eq ▸ h⟩ )).map (fun p : Prop => decide p) |>.cong (fun y => by simp)

include data in
theorem head_call {Y : Type} {code : Y → Word} (r : Y → X) (a : ∀ y,(S (r y)).C)
    (hr : Computes code (fun y => enc (r y)))
    (ha : Read code (fun y => (S (r y)).wires) a) :
    Computes code (fun y => (wireIndex S).inspect enc ⟨r y,a y⟩) :=
  (wireIndex S).call (a := r) (v := a) hr (Book.listed (data.wires.read r hr) ha)

include data ops entries in
theorem read_selected {Y : Type} {code : Y → Word} (r : Y → X) (a : ∀ y,(S (r y)).C)
    (i : ∀ y,Fin (labels P ⟨r y,a y⟩).length)
    (hr : Computes code (fun y => enc (r y))) (ha : Read code (fun y => (S (r y)).wires) a)
    (hi : Counts code fun y => (i y).val) :
    Tape code (fun _ => Tape.number (n := n)) (fun y => select P ⟨r y,a y⟩ (i y)) :=
  ((read_labels P ops entries).read (fun y => ⟨r y,a y⟩) (head_call data r a hr ha)).getIndex hi

include data ops entries in
theorem catalog (h : n ≤ w) : Catalogued enc (fun x => (sort P h x).schema) w where
  narrow x a := by
    constructor
    · change (List.finRange (labels P ⟨x,a⟩).length).length ≤ w
      rw [List.length_finRange]
      exact (labels_bound P ⟨x,a⟩).trans h
    · intro i
      simpa only [sort,Sorted.schema,Tape.number,Encoding.unary,List.length_replicate] using
        i.isLt.le.trans ((labels_bound P ⟨x,a⟩).trans h)
  indices := data.wires
  values r a hr ha := Tape.range (((read_labels P ops entries).read
    (fun y => ⟨r y,a y⟩) (head_call data r a hr ha)).count)

theorem labels_positive [DecidableEq D] [Nonempty D] [∀ x,Algebra (S x).K (L x)]
    (A : ∀ x,(S x).C → Matrix D D (S x).K)
    (total : ∀ x a, ∑ j,P ⟨x,a⟩ j = (A x a).map (algebraMap (S x).K (L x)))
    (active : ∀ x a, let i := (S x).pin.symm (a,false)
      Images.Range (Physical.localFlatten (S x).table i.1 i.2) (A x a))
    (live : ∀ x,(S x).live) (a : HeadRequest S) : 0 < (labels P a).length := by
  let i := (S a.1).pin.symm (a.2,false)
  have nonzero : A a.1 a.2 ≠ 0 := by
    intro eq
    have acts := (active a.1 a.2).acts
    rw [eq,Matrix.zero_mul] at acts
    obtain ⟨z,hz⟩ := (Data.live_iff (S a.1)).mp (live a.1) i.1
    have entry := congrFun (congrFun acts (z i.2)) z
    exact hz (by simpa [Physical.localFlatten,i] using entry.symm)
  have some : ∃ j,P a j ≠ 0 := by
    by_contra! h
    have eq := total a.1 a.2
    change (∑ j,P a j) = _ at eq
    simp only [h,Finset.sum_const_zero] at eq
    apply nonzero
    ext x y
    apply (algebraMap (S a.1).K (L a.1)).injective
    simpa only [Matrix.zero_apply,map_zero,Matrix.map_apply] using congrFun (congrFun eq.symm x) y
  obtain ⟨j,hj⟩ := some
  exact List.length_pos_of_mem ((mem_labels P a j).mpr hj)

def base {h : n ≤ w} (live : ∀ a,0 < (labels P a).length) (x : X) :
    ClassicalSum.Tuple (Routing.Alphabet w) (sort P h x).sort := fun a => ⟨0,live ⟨x,a⟩⟩

include data ops entries in
theorem read_base (h : n ≤ w) (live : ∀ a,0 < (labels P a).length) :
    Tape enc (fun x => (sort P h x).schema.row) (base P (h := h) live) := by
  apply (catalog P data ops entries h).row
  intro Y code r a hr ha
  exact Builds.const _ []

include data in
theorem formal_scope {Y : Type} {code : Y → Word} (r : Y → X) {a : ℕ}
    (s : ∀ y,Tour.End ((S (r y)).formalSize a)) (hr : Computes code (fun y => enc (r y)))
    (hs : Tape code (fun _ => Tour.endCode) s) :
    Tape code (fun y => Tape.array (S (r y)).wires.name)
      (fun y => (S (r y)).vertexWires ((S (r y)).formalIncidence (s y)).1) :=
  (data.read r hr).formal_scope hs

end Holant.Channel.Filtration.Data.TerminalAlphabet
