import Holant.MachineFibreTerminalQuery
import Holant.MachineRegisteredConditions
import Holant.ListCases
import Holant.MachineOption
import Holant.MachineRegisteredSearch
import Holant.MachineTransitionTape

/-! The line variables use the physical wire names and bounded local slot names.
Their actual letters retain a terminal sector tag and its line number. An empty
letter list receives a single code whose decoded value is `none`. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration.Data.TerminalLineAlphabet

open Matrix Oracle Oracle.Book Oracle.Chart Oracle.Routing ClassicalSum
open scoped Classical
attribute [local instance] tupleSort Family.tupleEq

variable {X D : Type} [Fintype D] {enc : X → Word} {S : X → Data D}
  {K : X → Type} [∀ x,Field (K x)] {e : Oracle.Index K} {d a l w : ℕ}
  (P : ∀ q : HeadRequest S, Fin d → Matrix D D (K q.1))
  (lineCount : ∀ x,(S x).C → Fin a → Fin d → ℕ)

def registerBook (x : X) : Book ((S x).C × Fin a) :=
  (S x).wires.prod (Book.fin a)

def lineKeys (x : X) (k : (S x).C × Fin a) : List (Fin (d*l)) :=
  (List.finRange (d*l)).filter (fun z => decide <|
    let j := finProdFinEquiv.symm z
    P ⟨x,k.1⟩ j.1 ≠ 0 ∧ j.2.val < lineCount x k.1 k.2 j.1)

def keys (x : X) (k : (S x).C × Fin a) : List (Option (Fin (d*l))) :=
  if (lineKeys (l := l) P lineCount x k).length = 0 then [none]
  else (lineKeys (l := l) P lineCount x k).map some

theorem keys_positive (x : X) (k : (S x).C × Fin a) :
    0 < (keys (l := l) P lineCount x k).length := by
  unfold keys
  split <;> rename_i h
  · simp
  · simpa only [List.length_map] using Nat.pos_of_ne_zero h

theorem keys_bound (h : max 1 (d*l) ≤ w) (x : X) (k : (S x).C × Fin a) :
    (keys (l := l) P lineCount x k).length ≤ w := by
  unfold keys
  split
  · exact (le_max_left _ _).trans h
  · rw [List.length_map]
    exact (by
      simpa only [lineKeys,List.length_finRange] using
        List.length_filter_le (fun z : Fin (d*l) => decide <|
          let j := finProdFinEquiv.symm z
          P ⟨x,k.1⟩ j.1 ≠ 0 ∧ j.2.val < lineCount x k.1 k.2 j.1) (List.finRange (d*l))
      : (lineKeys (l := l) P lineCount x k).length ≤ d*l).trans ((le_max_right _ _).trans h)

theorem mem_keys_some (x : X) (k : (S x).C × Fin a) (z : Fin (d*l)) :
    some z ∈ keys (l := l) P lineCount x k ↔
      P ⟨x,k.1⟩ (finProdFinEquiv.symm z).1 ≠ 0 ∧
        (finProdFinEquiv.symm z).2.val < lineCount x k.1 k.2 (finProdFinEquiv.symm z).1 := by
  have hz : z ∈ lineKeys (l := l) P lineCount x k ↔
      P ⟨x,k.1⟩ (finProdFinEquiv.symm z).1 ≠ 0 ∧
        (finProdFinEquiv.symm z).2.val < lineCount x k.1 k.2 (finProdFinEquiv.symm z).1 := by simp [lineKeys]
  rw [← hz]
  unfold keys
  split <;> rename_i h
  · have empty : lineKeys (l := l) P lineCount x k = [] := List.length_eq_zero_iff.mp h
    simp [empty]
  · simp

theorem mem_keys_none (x : X) (k : (S x).C × Fin a) :
    none ∈ keys (l := l) P lineCount x k ↔ lineKeys (l := l) P lineCount x k = [] := by
  unfold keys
  split <;> rename_i h
  · simp [List.length_eq_zero_iff.mp h]
  · simp [← List.length_eq_zero_iff,h]

def sort (h : max 1 (d*l) ≤ w) (x : X) : Oracle.Sorted (Routing.Alphabet w) :=
  (registerBook (S := S) (a := a) x).numberedSort (fun k => (keys (l := l) P lineCount x k).length)
    (keys_bound (l := l) P lineCount h x)

def base {h : max 1 (d*l) ≤ w} (x : X) : ClassicalSum.Tuple (Routing.Alphabet w) (sort (l := l) P lineCount h x).sort :=
  (registerBook (S := S) (a := a) x).numberedBase _ (keys_bound (l := l) P lineCount h x) (keys_positive (l := l) P lineCount x)

def select (x : X) (k : (S x).C × Fin a) (j : Fin (keys (l := l) P lineCount x k).length) :
    Option (Fin d × Fin l) := ((keys (l := l) P lineCount x k).get j).map finProdFinEquiv.symm

theorem select_some (x : X) (k : (S x).C × Fin a) (i : Fin d) (j : Fin l)
    (live : P ⟨x,k.1⟩ i ≠ 0) (listed : j.val < lineCount x k.1 k.2 i) :
    ∃ r, select (l := l) P lineCount x k r = some (i,j) := by
  have hk := (mem_keys_some (l := l) P lineCount x k (finProdFinEquiv (i,j))).mpr (by rw [Equiv.symm_apply_apply]; exact ⟨live,listed⟩)
  obtain ⟨r,hr⟩ := List.mem_iff_get.mp hk
  exact ⟨r,by rw [select,hr,Option.map_some,Equiv.symm_apply_apply]⟩

theorem selected_live (x : X) (k : (S x).C × Fin a) (r : Fin (keys (l := l) P lineCount x k).length)
    {i : Fin d} {j : Fin l} (eq : select (l := l) P lineCount x k r = some (i,j)) :
    P ⟨x,k.1⟩ i ≠ 0 ∧ j.val < lineCount x k.1 k.2 i := by
  cases hk : (keys (l := l) P lineCount x k).get r with
  | none => rw [select,hk,Option.map_none] at eq; contradiction
  | some z =>
    have hz : finProdFinEquiv.symm z = (i,j) := Option.some.inj (by rw [select,hk,Option.map_some] at eq; exact eq)
    have mem := List.get_mem (keys (l := l) P lineCount x k) r
    rw [hk] at mem
    simpa only [hz] using (mem_keys_some (l := l) P lineCount x k z).mp mem

theorem keys_nodup (x : X) (k : (S x).C × Fin a) : (keys (l := l) P lineCount x k).Nodup := by
  unfold keys
  split
  · simp
  · exact ((List.nodup_finRange _).filter _).map (Option.some_injective _)

theorem select_injective (x : X) (k : (S x).C × Fin a) : Function.Injective (select (l := l) P lineCount x k) := by
  intro i j eq
  apply List.nodup_iff_injective_get.mp (keys_nodup (l := l) P lineCount x k)
  have h := congrArg (Option.map (finProdFinEquiv : Fin d × Fin l ≃ Fin (d*l))) eq
  simpa [select] using h

/-- A pure or padded slot accepts the identity line of the selected
physical sector. `none` denotes an incompatible code. -/
def selectFor (x : X) (k : (S x).C × Fin a) (slot : Fin d) (retained : Prop)
    (r : Fin (keys (l := l) P lineCount x k).length) : Option (Option (Fin l)) :=
  if retained then ((select (l := l) P lineCount x k r).filter (fun j => decide (j.1 = slot))).map (some ∘ Prod.snd)
  else ((select (l := l) P lineCount x k r).filter
    (fun j => decide (j.1 = slot ∧ j.2.val = 0))).map (fun _ => none)

theorem selectFor_registered (x : X) (k : (S x).C × Fin a) (slot : Fin d)
    (r : Fin (keys (l := l) P lineCount x k).length) (j : Fin l) :
    selectFor (l := l) P lineCount x k slot True r = some (some j) ↔ select (l := l) P lineCount x k r = some (slot,j) := by
  cases q : select (l := l) P lineCount x k r with
  | none => simp [selectFor,q]
  | some s =>
    obtain ⟨a,b⟩ := s
    by_cases h : a = slot <;> simp [selectFor,q,h,Function.comp_def]

theorem selectFor_padded (x : X) (k : (S x).C × Fin a) (slot : Fin d)
    (r : Fin (keys (l := l) P lineCount x k).length) :
    selectFor (l := l) P lineCount x k slot False r = some none ↔
      ∃ j : Fin l,j.val = 0 ∧ select (l := l) P lineCount x k r = some (slot,j) := by
  cases q : select (l := l) P lineCount x k r with
  | none => simp [selectFor,q]
  | some s =>
    obtain ⟨i,j⟩ := s
    by_cases h : i = slot <;> by_cases z : j.val = 0 <;> simp [selectFor,q,h,z]

section Identity
variable [NeZero l]

/-- The default is selected separately for each physical sector. -/
def identityCode (x : X) (k : (S x).C × Fin a) (slot : Fin d)
    (live : P ⟨x,k.1⟩ slot ≠ 0) (positive : 0 < lineCount x k.1 k.2 slot) :
    Fin (keys (l := l) P lineCount x k).length :=
  Classical.choose (select_some (l := l) P lineCount x k slot ⟨0,NeZero.pos l⟩ live positive)

theorem identityCode_select (x : X) (k : (S x).C × Fin a) (slot : Fin d)
    (live : P ⟨x,k.1⟩ slot ≠ 0) (positive : 0 < lineCount x k.1 k.2 slot) :
    select (l := l) P lineCount x k (identityCode P lineCount x k slot live positive) =
      some (slot,⟨0,NeZero.pos l⟩) :=
  Classical.choose_spec (select_some (l := l) P lineCount x k slot ⟨0,NeZero.pos l⟩ live positive)

theorem identityCode_padded (x : X) (k : (S x).C × Fin a) (slot : Fin d)
    (live : P ⟨x,k.1⟩ slot ≠ 0) (positive : 0 < lineCount x k.1 k.2 slot) :
    selectFor (l := l) P lineCount x k slot False
      (identityCode P lineCount x k slot live positive) = some none :=
  (selectFor_padded (l := l) P lineCount x k slot _).mpr
    ⟨⟨0,NeZero.pos l⟩,rfl,identityCode_select P lineCount x k slot live positive⟩

theorem identityCode_unique (x : X) (k : (S x).C × Fin a) (slot : Fin d)
    (live : P ⟨x,k.1⟩ slot ≠ 0) (positive : 0 < lineCount x k.1 k.2 slot)
    (r : Fin (keys (l := l) P lineCount x k).length) :
    selectFor (l := l) P lineCount x k slot False r = some none ↔
      r = identityCode P lineCount x k slot live positive := by
  constructor
  · intro h
    obtain ⟨j,hj,h⟩ := (selectFor_padded (l := l) P lineCount x k slot r).mp h
    have eq : j = ⟨0,NeZero.pos l⟩ := Fin.ext hj
    apply select_injective (l := l) P lineCount x k
    rw [h,eq,identityCode_select]
  · rintro rfl
    exact identityCode_padded P lineCount x k slot live positive

end Identity

variable (data : InputData enc S) (ops : e.RingOps false (fun _ => True) enc)
  (pRead : ∀ i, MatRead ((wireIndex S).inspect enc) (e.pull Sigma.fst) (fun q => P q i))
  (countRead : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (k : ∀ y,(S (r y)).C × Fin a),
    Computes code (fun y => enc (r y)) → Read code (fun y => registerBook (S := S) (a := a) (r y)) k →
    ∀ i, Counts code (fun y => lineCount (r y) (k y).1 (k y).2 i))

include data in
theorem placeBook_list : Listable enc (registerBook (S := S) (a := a)) :=
  Book.list_prod data.wires (Book.list_fin (.const _ a))

include data ops pRead countRead in
theorem read_lineKeys {Y : Type} {code : Y → Word} (r : Y → X) (k : ∀ y,(S (r y)).C × Fin a)
    (hr : Computes code (fun y => enc (r y))) (hk : Read code (fun y => registerBook (S := S) (a := a) (r y)) k) :
    Tape code (fun _ => Tape.array (Tape.number (n := d*l))) (fun y => lineKeys (l := l) P lineCount (r y) (k y)) := by
  apply (Tape.range (.const _ (d*l))).filter
  intro Z source u z hu hz
  have hr' := hr.read u hu
  have hk' := hk.read u hu
  have head := TerminalAlphabet.head_call data (r ∘ u) (fun p => (k (u p)).1) hr' (Book.left hk')
  have ops' := ops.read (r ∘ u) hr'
  have test (j : Fin d × Fin l) : Tests source (fun p => z p = finProdFinEquiv j) :=
    (hz.finite.eq (.const _ (finProdFinEquiv j).val)).iff (fun _ => Fin.ext_iff.symm)
  have values (j : Fin d × Fin l) : Tests source (fun p =>
      P ⟨r (u p),(k (u p)).1⟩ j.1 ≠ 0 ∧ j.2.val < lineCount (r (u p)) (k (u p)).1 (k (u p)).2 j.1) :=
    (((pRead j.1).read (fun p => ⟨r (u p),(k (u p)).1⟩) head).eq
      (MatRead.zero ops' D D)).not.and ((Unary.const _ j.2.val).lt (countRead (r ∘ u) _ hr' hk' j.1))
  have all := Known.all fun j : Fin d × Fin l => (test j).imp (values j)
  exact (all.iff (fun p => by
    constructor
    · intro h
      exact h (finProdFinEquiv.symm (z p)) (finProdFinEquiv.apply_symm_apply _).symm
    · intro h j hj
      rw [hj,Equiv.symm_apply_apply] at h
      exact h)).map (fun p : Prop => decide p) |>.cong (fun _ => by simp)

include data ops pRead countRead in
theorem read_keys {Y : Type} {code : Y → Word} (r : Y → X) (k : ∀ y,(S (r y)).C × Fin a)
    (hr : Computes code (fun y => enc (r y))) (hk : Read code (fun y => registerBook (S := S) (a := a) (r y)) k) :
    Tape code (fun _ => Tape.array (Tape.opt (Tape.number (n := d*l))))
      (fun y => keys (l := l) P lineCount (r y) (k y)) := by
  have read := read_lineKeys (l := l) P lineCount data ops pRead countRead r k hr hk
  exact Tape.choose (read.count.eq (.const _ 0)) ((Tape.none _ _).singleton)
    (read.map (fun _ _ _ hz => hz.some))

include data ops pRead countRead in
theorem catalog (h : max 1 (d*l) ≤ w) : Catalogued enc (fun x => (sort (l := l) P lineCount h x).schema) w :=
  Book.numbered_catalogued (bounds := keys_bound (l := l) P lineCount h) (placeBook_list data)
    (fun r k hr hk => (read_keys (l := l) P lineCount data ops pRead countRead r k hr hk).count)

include data ops pRead countRead in
theorem read_base (h : max 1 (d*l) ≤ w) :
    Tape enc (fun x => (sort (l := l) P lineCount h x).schema.row) (base (l := l) P lineCount (h := h)) :=
  Book.numbered_base (bounds := keys_bound (l := l) P lineCount h) (placeBook_list data)
    (fun r k hr hk => (read_keys (l := l) P lineCount data ops pRead countRead r k hr hk).count) (keys_positive P lineCount)

include data ops pRead countRead in
theorem read_selected_code {Y : Type} {code : Y → Word} (r : Y → X) (k : ∀ y,(S (r y)).C × Fin a)
    (hr : Computes code (fun y => enc (r y))) (hk : Read code (fun y => registerBook (S := S) (a := a) (r y)) k)
    (j : ∀ y,Fin (keys (l := l) P lineCount (r y) (k y)).length) (hj : Counts code (fun y => (j y).val)) :
    Tape code (fun _ => Tape.opt (Tape.number (n := d*l)))
      (fun y => (keys (l := l) P lineCount (r y) (k y)).get (j y)) :=
  (read_keys (l := l) P lineCount data ops pRead countRead r k hr hk).getIndex hj

include data ops pRead countRead in
theorem read_selected {Y : Type} {code : Y → Word} (r : Y → X) (k : ∀ y,(S (r y)).C × Fin a)
    (hr : Computes code (fun y => enc (r y))) (hk : Read code (fun y => registerBook (S := S) (a := a) (r y)) k)
    (j : ∀ y,Fin (keys (l := l) P lineCount (r y) (k y)).length) (hj : Counts code (fun y => (j y).val)) :
    Tape code (fun _ => Tape.opt (Tape.pair (Tape.number (n := d)) (Tape.number (n := l))))
      (fun y => select (l := l) P lineCount (r y) (k y) (j y)) := by
  apply (read_selected_code (l := l) P lineCount data ops pRead countRead r k hr hk j hj).mapOption
  intro Z source u z _ hz
  exact Tape.of_pair (hz.finite.div (.const _ l)) (hz.finite.mod (.const _ l))

section IdentityRead
variable [NeZero l]

include data ops pRead countRead in
theorem read_identityCode {Y : Type} {code : Y → Word} (r : Y → X)
    (k : ∀ y,(S (r y)).C × Fin a) (slot : Y → Fin d)
    (hr : Computes code (fun y => enc (r y)))
    (hk : Read code (fun y => registerBook (S := S) (a := a) (r y)) k)
    (slotRead : Tape code (fun _ => Tape.number) slot)
    (live : ∀ y,P ⟨r y,(k y).1⟩ (slot y) ≠ 0)
    (positive : ∀ y,0 < lineCount (r y) (k y).1 (k y).2 (slot y)) :
    Counts code (fun y => (identityCode (l := l) P lineCount (r y) (k y) (slot y) (live y) (positive y)).val) := by
  let len (y : Y) := (keys (l := l) P lineCount (r y) (k y)).length
  let target (y : Y) := identityCode (l := l) P lineCount (r y) (k y) (slot y) (live y) (positive y)
  let test (y : Y) (j : Fin (len y)) :=
    select (l := l) P lineCount (r y) (k y) j = some (slot y,⟨0,NeZero.pos l⟩)
  have count : Counts code len := (read_keys (l := l) P lineCount data ops pRead countRead r k hr hk).count
  apply Oracle.find_unique_index count test ?_ target ?_
  · intro Z src t i ht hi
    have actual := read_selected (l := l) P lineCount data ops pRead countRead (r ∘ t)
      (fun z => k (t z)) (hr.read t ht) (hk.read t ht) i hi
    have zero : Tape src (fun _ => Tape.number (n := l)) (fun _ => ⟨0,NeZero.pos l⟩) :=
      (show Counts src (fun _ => 0) from .const _ 0)
    have wanted : Tape src (fun _ => Tape.opt (Tape.pair (Tape.number (n := d)) (Tape.number (n := l))))
        (fun z => some (slot (t z),⟨0,NeZero.pos l⟩)) :=
      ((slotRead.read t ht).of_pair zero).some
    exact actual.eq wanted (fun _ => Tape.opt_injective (Tape.pair_inj Tape.number_unique Tape.number_unique))
  · intro y j
    constructor
    · intro eq
      exact select_injective (l := l) P lineCount (r y) (k y)
        (eq.trans (identityCode_select P lineCount (r y) (k y) (slot y) (live y) (positive y)).symm)
    · intro eq
      rw [eq]
      exact identityCode_select P lineCount (r y) (k y) (slot y) (live y) (positive y)

end IdentityRead

include data ops pRead countRead in
theorem read_at_place (bound : max 1 (d*l) ≤ w) {Y : Type} {code : Y → Word}
    (r : Y → X) (k : ∀ y,(S (r y)).C × Fin a)
    (hr : Computes code (fun y => enc (r y))) (hk : Read code (fun y => registerBook (S := S) (a := a) (r y)) k)
    (v : ∀ y,ClassicalSum.Tuple (Routing.Alphabet w) (sort (l := l) P lineCount bound (r y)).sort)
    (hv : Tape code (fun y => (sort (l := l) P lineCount bound (r y)).schema.row) v) :
    Tape code (fun _ => Tape.opt (Tape.pair (Tape.number (n := d)) (Tape.number (n := l))))
      (fun y => select (l := l) P lineCount (r y) (k y) (v y (k y))) := by
  have letter := ((catalog (l := l) P lineCount data ops pRead countRead bound).read r hr).cell hv hk
  exact read_selected (l := l) P lineCount data ops pRead countRead r k hr hk _ letter.finite

include data ops pRead countRead in
theorem read_selectFor {Y : Type} {code : Y → Word} (r : Y → X) (k : ∀ y,(S (r y)).C × Fin a)
    (hr : Computes code (fun y => enc (r y))) (hk : Read code (fun y => registerBook (S := S) (a := a) (r y)) k)
    (j : ∀ y,Fin (keys (l := l) P lineCount (r y) (k y)).length) (hj : Counts code (fun y => (j y).val))
    (slot : Y → Fin d) (slotRead : Tape code (fun _ => Tape.number) slot)
    (retained : Y → Prop) (kind : Tests code retained) :
    Tape code (fun _ => Tape.opt (Tape.opt (Tape.number (n := l))))
      (fun y => selectFor (l := l) P lineCount (r y) (k y) (slot y) (retained y) (j y)) := by
  let pairCode := Tape.pair (Tape.number (n := d)) (Tape.number (n := l))
  let outCode := Tape.opt (Tape.number (n := l))
  have read := read_selected (l := l) P lineCount data ops pRead countRead r k hr hk j hj
  have filtered := read.filterOption (p := fun y pair => decide (pair.1 = slot y)) fun u z hu hz =>
    (hz.fst.eq (slotRead.read u hu) (fun _ => Tape.number_unique)).map (fun p : Prop => decide p) |>.cong (fun _ => by simp)
  have registered : Tape code (fun _ => Tape.opt outCode)
      (fun y => ((select (l := l) P lineCount (r y) (k y) (j y)).filter
        (fun t => decide (t.1 = slot y))).map (some ∘ Prod.snd)) :=
    filtered.mapOption (a := fun _ => pairCode) (fun _ _ _ hz => hz.snd.some)
  have identity := filtered.filterOption (p := fun y pair => decide (pair.2.val = 0)) fun u z hu hz =>
    (hz.snd.finite.eq (.const _ 0)).map (fun p : Prop => decide p) |>.cong (fun _ => by simp)
  have padded : Tape code (fun _ => Tape.opt outCode)
      (fun y => (((select (l := l) P lineCount (r y) (k y) (j y)).filter
        (fun t => decide (t.1 = slot y))).filter (fun t => decide (t.2.val = 0))).map (fun _ => none)) :=
    identity.mapOption (a := fun _ => pairCode) (fun _ _ _ _ => Tape.none _ _)
  apply (Tape.choose kind registered padded).cong
  intro y
  by_cases h : retained y
  · simp [selectFor,h]
  · cases z : select (l := l) P lineCount (r y) (k y) (j y) with
    | none => simp [selectFor,h,z]
    | some pair =>
      rcases pair with ⟨i,v⟩
      by_cases e : i = slot y <;> by_cases f : v.val = 0 <;>
        simp [selectFor,h,z,e]

def wireLines (x : X) (c : (S x).C) : List ((S x).C × Fin a) :=
  (List.finRange a).map (Prod.mk c)

omit [Fintype D] in
theorem read_wireLines {Y : Type} {code : Y → Word} (r : Y → X) (c : ∀ y,(S (r y)).C)
    (hc : Read code (fun y => (S (r y)).wires) c) :
    Tape code (fun y => Tape.array (registerBook (S := S) (a := a) (r y)).name) (fun y => wireLines (S := S) (a := a) (r y) (c y)) := by
  apply (Tape.range (.const _ a)).map
  intro Z source s i hs hi
  exact Book.pair (hc.read s hs) hi


/-- On a retained place, the admissible physical letters are in bijection
with the numerical line indices of the selected packet. -/
def packetCodes {b : ℕ} (bound : d ≤ b) (q : TerminalAlphabet.Queries P bound)
    (k : (S q.1).C × Fin a)
    (small : lineCount q.1 k.1 k.2 (TerminalAlphabet.chosen P bound q k.1) ≤ l) :
    Fin (lineCount q.1 k.1 k.2 (TerminalAlphabet.chosen P bound q k.1)) ≃
      {r : Fin (keys (l := l) P lineCount q.1 k).length //
        ∃ j : Fin l, selectFor (l := l) P lineCount q.1 k
          (TerminalAlphabet.chosen P bound q k.1) True r = some (some j)} := by
  let s := TerminalAlphabet.chosen P bound q k.1
  have live := TerminalAlphabet.chosen_live P bound q k.1
  let I := Fin (lineCount q.1 k.1 k.2 s)
  have existsCode (j : I) := select_some P lineCount q.1 k s (Fin.castLE small j) live j.isLt
  choose code h using existsCode
  let g := fun j : I => (⟨code j, Fin.castLE small j,
    (selectFor_registered P lineCount q.1 k s (code j) _).mpr (h j)⟩ :
      {r : Fin (keys (l := l) P lineCount q.1 k).length //
        ∃ z : Fin l, selectFor (l := l) P lineCount q.1 k s True r = some (some z)})
  refine Equiv.ofBijective g ⟨?_,?_⟩
  · intro i j e
    have eq : code i = code j := congrArg Subtype.val e
    have same := (h i).symm.trans ((congrArg (select (l := l) P lineCount q.1 k) eq).trans (h j))
    exact Fin.ext (congrArg (fun t : Fin d × Fin l => t.2.val) (Option.some.inj same))
  · rintro ⟨r,j,hj⟩
    have eq := (selectFor_registered P lineCount q.1 k s r j).mp hj
    let i : I := ⟨j.val,(selected_live P lineCount q.1 k r eq).2⟩
    exact ⟨i,Subtype.ext (select_injective (l := l) P lineCount q.1 k ((h i).trans eq.symm))⟩

include data ops pRead countRead in
theorem read_packet_code {b : ℕ} (bound : d ≤ b) {Y : Type} {code : Y → Word}
    (r : Y → TerminalAlphabet.Queries P bound) (k : ∀ y,(S (r y).1).C × Fin a)
    (hr : Computes code (fun y => TerminalAlphabet.choiceCode (enc := enc) P bound (r y)))
    (hk : Read code (fun y => registerBook (S := S) (a := a) (r y).1) k)
    (j : ∀ y,Fin (keys (l := l) P lineCount (r y).1 (k y)).length)
    (hj : Counts code (fun y => (j y).val)) (retained : Y → Prop) (kind : Tests code retained) :
    Tape code (fun _ => Tape.opt (Tape.opt (Tape.number (n := l))))
      (fun y => selectFor (l := l) P lineCount (r y).1 (k y)
        (TerminalAlphabet.chosen P bound (r y) (k y).1) (retained y) (j y)) :=
  read_selectFor (l := l) P lineCount data ops pRead countRead (fun y => (r y).1) k hr.fst hk j hj _
    (TerminalAlphabet.read_chosen P bound data ops pRead r _ hr (Book.left hk)) retained kind

section SelectedPacket
variable [NeZero d]

include data ops pRead countRead in
omit [NeZero d] in
theorem test_packet_valid {b : ℕ} (bound : d ≤ b) {Y : Type} {code : Y → Word}
    (r : Y → TerminalAlphabet.Queries P bound) (k : ∀ y,(S (r y).1).C × Fin a)
    (word : ∀ y,Fin (keys (l := l) P lineCount (r y).1 (k y)).length)
    (hr : Computes code (fun y => TerminalAlphabet.choiceCode (enc := enc) P bound (r y)))
    (hk : Read code (fun y => registerBook (S := S) (a := a) (r y).1) k)
    (hw : Counts code (fun y => (word y).val)) :
    Tests code (fun y => ∃ z : Fin l,selectFor (l := l) P lineCount (r y).1 (k y)
      (TerminalAlphabet.chosen P bound (r y) (k y).1) True (word y) = some (some z)) := by
  have read := read_packet_code (l := l) P lineCount data ops pRead countRead bound r k hr hk word hw
    (fun _ => True) (Known.const _ True)
  apply (read.isSome.map (· = true)).iff
  intro y
  cases q : select (l := l) P lineCount (r y).1 (k y) (word y) with
  | none => simp [selectFor,q]
  | some value =>
    rcases value with ⟨i,j⟩
    by_cases h : i = TerminalAlphabet.chosen P bound (r y) (k y).1 <;> simp [selectFor,q,h]

def selectedPacketIndex {b : ℕ} (bound : d ≤ b) (q : TerminalAlphabet.Queries P bound)
    (k : (S q.1).C × Fin a) (word : Fin (keys (l := l) P lineCount q.1 k).length)
    (live : ∃ z : Fin l,selectFor (l := l) P lineCount q.1 k
      (TerminalAlphabet.chosen P bound q k.1) True word = some (some z)) :
    Fin (lineCount q.1 k.1 k.2 (TerminalAlphabet.chosen P bound q k.1)) := by
  let z := Classical.choose live
  have read := Classical.choose_spec live
  have pair := (selectFor_registered (l := l) P lineCount q.1 k
    (TerminalAlphabet.chosen P bound q k.1) word z).mp read
  exact ⟨z.val,((selected_live (l := l) P lineCount q.1 k word pair).2)⟩

omit [NeZero d] in
theorem packetCodes_select {b : ℕ} (bound : d ≤ b) (q : TerminalAlphabet.Queries P bound)
    (k : (S q.1).C × Fin a)
    (small : lineCount q.1 k.1 k.2 (TerminalAlphabet.chosen P bound q k.1) ≤ l)
    (z : Fin (lineCount q.1 k.1 k.2 (TerminalAlphabet.chosen P bound q k.1))) :
    select (l := l) P lineCount q.1 k ((packetCodes P lineCount bound q k small z).val) =
      some (TerminalAlphabet.chosen P bound q k.1,Fin.castLE small z) := by
  exact Classical.choose_spec (select_some (l := l) P lineCount q.1 k
    (TerminalAlphabet.chosen P bound q k.1) (Fin.castLE small z)
    (TerminalAlphabet.chosen_live P bound q k.1) z.isLt)

omit [NeZero d] in
theorem selectedPacketIndex_packetCodes {b : ℕ} (bound : d ≤ b)
    (q : TerminalAlphabet.Queries P bound) (k : (S q.1).C × Fin a)
    (small : lineCount q.1 k.1 k.2 (TerminalAlphabet.chosen P bound q k.1) ≤ l)
    (z : Fin (lineCount q.1 k.1 k.2 (TerminalAlphabet.chosen P bound q k.1))) :
    selectedPacketIndex P lineCount bound q k ((packetCodes P lineCount bound q k small z).val)
      ((packetCodes P lineCount bound q k small z).property) = z := by
  apply Fin.ext
  let word := (packetCodes P lineCount bound q k small z).val
  let live := (packetCodes P lineCount bound q k small z).property
  have eq := (selectFor_registered (l := l) P lineCount q.1 k
    (TerminalAlphabet.chosen P bound q k.1) word (Classical.choose live)).mp
      (Classical.choose_spec live)
  have direct := packetCodes_select P lineCount bound q k small z
  have same := Option.some.inj (eq.symm.trans direct)
  exact congrArg (fun t : Fin d × Fin l => t.2.val) same

def selectedPacketCode {b : ℕ} (bound : d ≤ b) (q : TerminalAlphabet.Queries P bound)
    (k : (S q.1).C × Fin a)
    (small : lineCount q.1 k.1 k.2 (TerminalAlphabet.chosen P bound q k.1) ≤ l) :
    Fin (lineCount q.1 k.1 k.2 (TerminalAlphabet.chosen P bound q k.1)) ↪
      Fin (keys (l := l) P lineCount q.1 k).length :=
  (packetCodes P lineCount bound q k small).toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩

/-- Use the same packet indices to identify the selected terminal letters
with a physical line catalogue. -/
def packetRelabel {b : ℕ} (bound : d ≤ b) (q : TerminalAlphabet.Queries P bound)
    (k : (S q.1).C × Fin a)
    (small : lineCount q.1 k.1 k.2 (TerminalAlphabet.chosen P bound q k.1) ≤ l)
    {N : Type}
    (names : Fin (lineCount q.1 k.1 k.2 (TerminalAlphabet.chosen P bound q k.1)) ≃ N) :
    {r : Fin (keys (l := l) P lineCount q.1 k).length //
      ∃ j : Fin l,selectFor (l := l) P lineCount q.1 k
        (TerminalAlphabet.chosen P bound q k.1) True r = some (some j)} ≃ N :=
  (packetCodes P lineCount bound q k small).symm.trans names

omit [NeZero d] in
theorem packetRelabel_code {b : ℕ} (bound : d ≤ b) (q : TerminalAlphabet.Queries P bound)
    (k : (S q.1).C × Fin a)
    (small : lineCount q.1 k.1 k.2 (TerminalAlphabet.chosen P bound q k.1) ≤ l)
    {N : Type}
    (names : Fin (lineCount q.1 k.1 k.2 (TerminalAlphabet.chosen P bound q k.1)) ≃ N)
    (i : Fin (lineCount q.1 k.1 k.2 (TerminalAlphabet.chosen P bound q k.1))) :
    packetRelabel P lineCount bound q k small names (packetCodes P lineCount bound q k small i) = names i := by
  simp [packetRelabel]

def packetRelabelBySize {b n : ℕ} (bound : d ≤ b) (q : TerminalAlphabet.Queries P bound)
    (k : (S q.1).C × Fin a)
    (small : lineCount q.1 k.1 k.2 (TerminalAlphabet.chosen P bound q k.1) ≤ l)
    (same : n = lineCount q.1 k.1 k.2 (TerminalAlphabet.chosen P bound q k.1))
    {N : Type} (names : Fin n ≃ N) :
    {r : Fin (keys (l := l) P lineCount q.1 k).length //
      ∃ j : Fin l,selectFor (l := l) P lineCount q.1 k
        (TerminalAlphabet.chosen P bound q k.1) True r = some (some j)} ≃ N :=
  packetRelabel P lineCount bound q k small ((finCongr same).symm.trans names)

omit [NeZero d] in
theorem packetRelabelBySize_code {b n : ℕ} (bound : d ≤ b) (q : TerminalAlphabet.Queries P bound)
    (k : (S q.1).C × Fin a)
    (small : lineCount q.1 k.1 k.2 (TerminalAlphabet.chosen P bound q k.1) ≤ l)
    (same : n = lineCount q.1 k.1 k.2 (TerminalAlphabet.chosen P bound q k.1))
    {N : Type} (names : Fin n ≃ N) (i : Fin n) :
    packetRelabelBySize P lineCount bound q k small same names
      (packetCodes P lineCount bound q k small (finCongr same i)) = names i := by
  simp [packetRelabelBySize,packetRelabel_code]

def decodeSelectedPacket {b : ℕ} (bound : d ≤ b) (q : TerminalAlphabet.Queries P bound)
    (k : (S q.1).C × Fin a) (word : Fin (keys (l := l) P lineCount q.1 k).length) :
    Option (Fin (lineCount q.1 k.1 k.2 (TerminalAlphabet.chosen P bound q k.1))) :=
  if h : ∃ z : Fin l,selectFor (l := l) P lineCount q.1 k
    (TerminalAlphabet.chosen P bound q k.1) True word = some (some z)
  then some (selectedPacketIndex P lineCount bound q k word h) else none

omit [NeZero d] in
theorem selectedPacketCode_range {b : ℕ} (bound : d ≤ b)
    (q : TerminalAlphabet.Queries P bound) (k : (S q.1).C × Fin a)
    (small : lineCount q.1 k.1 k.2 (TerminalAlphabet.chosen P bound q k.1) ≤ l)
    (word : Fin (keys (l := l) P lineCount q.1 k).length) :
    (∃ z : Fin l,selectFor (l := l) P lineCount q.1 k
      (TerminalAlphabet.chosen P bound q k.1) True word = some (some z)) ↔
      word ∈ Set.range (selectedPacketCode P lineCount bound q k small) := by
  constructor
  · intro valid
    let z := selectedPacketIndex P lineCount bound q k word valid
    refine ⟨z,?_⟩
    apply select_injective (l := l) P lineCount q.1 k
    have h := (selectFor_registered (l := l) P lineCount q.1 k
      (TerminalAlphabet.chosen P bound q k.1) word (Classical.choose valid)).mp
        (Classical.choose_spec valid)
    have result := (packetCodes_select P lineCount bound q k small z).trans h.symm
    exact result
  · rintro ⟨z,rfl⟩
    exact (packetCodes P lineCount bound q k small z).property

omit [NeZero d] in
theorem decodeSelectedPacket_code {b : ℕ} (bound : d ≤ b)
    (q : TerminalAlphabet.Queries P bound) (k : (S q.1).C × Fin a)
    (small : lineCount q.1 k.1 k.2 (TerminalAlphabet.chosen P bound q k.1) ≤ l)
    (z : Fin (lineCount q.1 k.1 k.2 (TerminalAlphabet.chosen P bound q k.1))) :
    decodeSelectedPacket P lineCount bound q k (selectedPacketCode P lineCount bound q k small z) = some z := by
  have valid := (packetCodes P lineCount bound q k small z).property
  unfold decodeSelectedPacket
  split
  · exact congrArg some (selectedPacketIndex_packetCodes P lineCount bound q k small z)
  · contradiction

omit [NeZero d] in
theorem selectedPacketIndex_value {b : ℕ} (bound : d ≤ b) (q : TerminalAlphabet.Queries P bound)
    (k : (S q.1).C × Fin a) (word : Fin (keys (l := l) P lineCount q.1 k).length)
    (live : ∃ z : Fin l,selectFor (l := l) P lineCount q.1 k
      (TerminalAlphabet.chosen P bound q k.1) True word = some (some z)) :
    selectFor (l := l) P lineCount q.1 k (TerminalAlphabet.chosen P bound q k.1) True word =
      some (some ⟨(selectedPacketIndex P lineCount bound q k word live).val,
        (Classical.choose live).isLt⟩) := by
  exact Classical.choose_spec live

include data ops pRead countRead in
omit [NeZero d] in
theorem read_selectedPacketIndex {b : ℕ} (bound : d ≤ b) {Y : Type} {code : Y → Word}
    (r : Y → TerminalAlphabet.Queries P bound) (k : ∀ y,(S (r y).1).C × Fin a)
    (word : ∀ y,Fin (keys (l := l) P lineCount (r y).1 (k y)).length)
    (hr : Computes code (fun y => TerminalAlphabet.choiceCode (enc := enc) P bound (r y)))
    (hk : Read code (fun y => registerBook (S := S) (a := a) (r y).1) k)
    (hw : Counts code (fun y => (word y).val))
    (live : ∀ y,∃ z : Fin l,selectFor (l := l) P lineCount (r y).1 (k y)
      (TerminalAlphabet.chosen P bound (r y) (k y).1) True (word y) = some (some z)) :
    Counts code (fun y => (selectedPacketIndex P lineCount bound (r y) (k y) (word y) (live y)).val) := by
  have optional := read_packet_code (l := l) P lineCount data ops pRead countRead bound r k hr hk word hw
    (fun _ => True) (Known.const _ True)
  let value (y : Y) := selectFor (l := l) P lineCount (r y).1 (k y)
    (TerminalAlphabet.chosen P bound (r y) (k y).1) True (word y)
  have first (y : Y) : (value y).isSome := by
    change (selectFor (l := l) P lineCount _ _ _ True _).isSome
    rw [Classical.choose_spec (live y)]
    rfl
  have outer := optional.get first
  have exactOuter (y : Y) : (value y).get (first y) = some (Classical.choose (live y)) := by
    exact Option.some.inj ((Option.some_get (first y)).trans (Classical.choose_spec (live y)))
  have second (y : Y) : ((value y).get (first y)).isSome := by
    rw [exactOuter]
    rfl
  have inner := outer.get second
  have equal (y : Y) : ((value y).get (first y)).get (second y) = Classical.choose (live y) := by
    exact Option.some.inj ((Option.some_get (second y)).trans (exactOuter y))
  exact inner.finite.cong (fun y => congrArg Fin.val (equal y))

/-- A total packet index agrees with the selected physical line whenever the
letter belongs to the current sector.  Other letters use the first index. -/
def selectedPacketTotal {b : ℕ} (bound : d ≤ b) (q : TerminalAlphabet.Queries P bound)
    (k : (S q.1).C × Fin a) (word : Fin (keys (l := l) P lineCount q.1 k).length)
    (positive : 0 < lineCount q.1 k.1 k.2 (TerminalAlphabet.chosen P bound q k.1)) :
    Fin (lineCount q.1 k.1 k.2 (TerminalAlphabet.chosen P bound q k.1)) :=
  if live : ∃ z : Fin l,selectFor (l := l) P lineCount q.1 k
      (TerminalAlphabet.chosen P bound q k.1) True word = some (some z) then
    selectedPacketIndex P lineCount bound q k word live
  else ⟨0,positive⟩

omit [NeZero d] in
theorem selectedPacketTotal_code {b : ℕ} (bound : d ≤ b)
    (q : TerminalAlphabet.Queries P bound) (k : (S q.1).C × Fin a)
    (small : lineCount q.1 k.1 k.2 (TerminalAlphabet.chosen P bound q k.1) ≤ l)
    (positive : 0 < lineCount q.1 k.1 k.2 (TerminalAlphabet.chosen P bound q k.1))
    (z : Fin (lineCount q.1 k.1 k.2 (TerminalAlphabet.chosen P bound q k.1))) :
    selectedPacketTotal P lineCount bound q k
      (selectedPacketCode P lineCount bound q k small z) positive = z := by
  have live := (packetCodes P lineCount bound q k small z).property
  unfold selectedPacketTotal
  split
  · exact selectedPacketIndex_packetCodes P lineCount bound q k small z
  · contradiction

include data ops pRead countRead in
omit [NeZero d] in
theorem read_selectedPacketTotal {b : ℕ} (bound : d ≤ b) {Y : Type} {code : Y → Word}
    (r : Y → TerminalAlphabet.Queries P bound) (k : ∀ y,(S (r y).1).C × Fin a)
    (word : ∀ y,Fin (keys (l := l) P lineCount (r y).1 (k y)).length)
    (hr : Computes code (fun y => TerminalAlphabet.choiceCode (enc := enc) P bound (r y)))
    (hk : Read code (fun y => registerBook (S := S) (a := a) (r y).1) k)
    (hw : Counts code (fun y => (word y).val))
    (positive : ∀ y,0 < lineCount (r y).1 (k y).1 (k y).2
      (TerminalAlphabet.chosen P bound (r y) (k y).1)) :
    Counts code (fun y => (selectedPacketTotal P lineCount bound (r y) (k y) (word y) (positive y)).val) := by
  let live (y : Y) := ∃ z : Fin l,selectFor (l := l) P lineCount (r y).1 (k y)
    (TerminalAlphabet.chosen P bound (r y) (k y).1) True (word y) = some (some z)
  have test : Tests code live := test_packet_valid P lineCount data ops pRead countRead
    bound r k word hr hk hw
  apply Tape.cases live test
  · have read := read_selectedPacketIndex P lineCount data ops pRead countRead bound
      (fun y : {y // live y} => r y.val) (fun y => k y.val) (fun y => word y.val)
      (hr.read Subtype.val (.identity _)) (hk.read Subtype.val (.identity _))
      (hw.read Subtype.val (.identity _)) (fun y => y.property)
    apply read.cong
    intro y
    have hy := y.property
    unfold live at hy
    simp only [selectedPacketTotal,hy,dite_true]
  · have zero : Counts (fun y : {y // ¬live y} => code y.val) (fun _ => 0) := .const _ 0
    apply zero.cong
    intro y
    have hy := y.property
    unfold live at hy
    simp only [selectedPacketTotal,hy,dite_false]

include data ops pRead countRead in
omit [NeZero d] in
theorem read_selectedPacketAtRow {b : ℕ} (bound : d ≤ b) (width : max 1 (d*l) ≤ w)
    {Y : Type} {code : Y → Word} (r : Y → TerminalAlphabet.Queries P bound)
    (k : ∀ y,(S (r y).1).C × Fin a)
    (row : ∀ y,ClassicalSum.Tuple (Routing.Alphabet w) (sort (l := l) P lineCount width (r y).1).sort)
    (hr : Computes code (fun y => TerminalAlphabet.choiceCode (enc := enc) P bound (r y)))
    (hk : Read code (fun y => registerBook (S := S) (a := a) (r y).1) k)
    (hrow : Tape code (fun y => (sort (l := l) P lineCount width (r y).1).schema.row) row)
    (live : ∀ y,∃ z : Fin l,selectFor (l := l) P lineCount (r y).1 (k y)
      (TerminalAlphabet.chosen P bound (r y) (k y).1) True (row y (k y)) = some (some z)) :
    Counts code (fun y =>
      (selectedPacketIndex P lineCount bound (r y) (k y) (row y (k y)) (live y)).val) := by
  have letter := ((catalog (l := l) P lineCount data ops pRead countRead width).read
    (fun y => (r y).1) hr.fst).cell hrow hk
  exact read_selectedPacketIndex P lineCount data ops pRead countRead bound r k _ hr hk letter.finite live

include data ops pRead countRead in
omit [NeZero d] in
theorem read_selectedPacketTotalAtRow {b : ℕ} (bound : d ≤ b) (width : max 1 (d*l) ≤ w)
    {Y : Type} {code : Y → Word} (r : Y → TerminalAlphabet.Queries P bound)
    (k : ∀ y,(S (r y).1).C × Fin a)
    (row : ∀ y,ClassicalSum.Tuple (Routing.Alphabet w) (sort (l := l) P lineCount width (r y).1).sort)
    (hr : Computes code (fun y => TerminalAlphabet.choiceCode (enc := enc) P bound (r y)))
    (hk : Read code (fun y => registerBook (S := S) (a := a) (r y).1) k)
    (hrow : Tape code (fun y => (sort (l := l) P lineCount width (r y).1).schema.row) row)
    (positive : ∀ y,0 < lineCount (r y).1 (k y).1 (k y).2
      (TerminalAlphabet.chosen P bound (r y) (k y).1)) :
    Counts code (fun y => (selectedPacketTotal P lineCount bound (r y) (k y)
      (row y (k y)) (positive y)).val) := by
  have letter := ((catalog (l := l) P lineCount data ops pRead countRead width).read
    (fun y => (r y).1) hr.fst).cell hrow hk
  exact read_selectedPacketTotal P lineCount data ops pRead countRead bound r k _ hr hk letter.finite positive

end SelectedPacket

section QueryIdentity
variable [NeZero d] [NeZero l]

def queryIdentityDefault {b : ℕ} (bound : d ≤ b) (width : max 1 (d*l) ≤ w)
    (positive : ∀ q : TerminalAlphabet.Queries P bound, ∀ k : (S q.1).C × Fin a,
      0 < lineCount q.1 k.1 k.2 (TerminalAlphabet.chosen P bound q k.1))
    (q : TerminalAlphabet.Queries P bound) :
    ClassicalSum.Tuple (Routing.Alphabet w) (sort (l := l) P lineCount width q.1).sort :=
  fun k => identityCode P lineCount q.1 k (TerminalAlphabet.chosen P bound q k.1)
    (TerminalAlphabet.chosen_live P bound q k.1) (positive q k)

include data ops pRead countRead in
omit [NeZero d] in
theorem read_queryIdentityDefault {b : ℕ} (bound : d ≤ b) (width : max 1 (d*l) ≤ w)
    (positive : ∀ q : TerminalAlphabet.Queries P bound, ∀ k : (S q.1).C × Fin a,
      0 < lineCount q.1 k.1 k.2 (TerminalAlphabet.chosen P bound q k.1)) :
    Tape (TerminalAlphabet.choiceCode (enc := enc) P bound)
      (fun q => (sort (l := l) P lineCount width q.1).schema.row)
      (queryIdentityDefault P lineCount bound width positive) := by
  let base : Computes (TerminalAlphabet.choiceCode (enc := enc) P bound) (fun q => enc q.1) := .first _ _
  apply ((catalog (l := l) P lineCount data ops pRead countRead width).read Sigma.fst base).row
  intro Y code r k hr hk
  have selected := TerminalAlphabet.read_chosen P bound data ops pRead r (fun y => (k y).1)
    hr (Book.left hk)
  exact read_identityCode (l := l) P lineCount data ops pRead countRead (fun y => (r y).1) k
    (fun y => TerminalAlphabet.chosen P bound (r y) (k y).1) hr.fst hk selected
    (fun y => TerminalAlphabet.chosen_live P bound (r y) (k y).1) (fun y => positive (r y) (k y))

end QueryIdentity

end Holant.Channel.Filtration.Data.TerminalLineAlphabet
