import Holant.ListVector

/-! Table lookup, formation, and summation with dependent indices. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Book
open Encoding

variable {X : Type} {enc : X → Word} {U : X → Type} {P : ∀ x, U x → Type}
  {a : ∀ x, Book (U x)} {b : ∀ x i, Book (P x i)}
  {v : ∀ x i, P x i} {i : ∀ x, U x}

theorem list_functions (h : Listable enc a) {N : ℕ} (hn : ∀ x, (a x).entries.length ≤ N)
    (hb : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (i : ∀ y, U (r y)),
      Computes code (fun y => enc (r y)) → Read code (fun y => a (r y)) i →
      Listable code (fun y => b (r y) (i y))) :
    Listable enc (fun x => functions (a x) (b x)) := by
  apply list_transport
  apply list_tuples h.count hn
  intro Y code r j hr hj
  exact hb r _ hr (at_slot (h.read r hr) j hj)

theorem length [∀ x, Fintype (U x)] (a : ∀ x, Book (U x)) (x : X) :
    (a x).entries.length = Fintype.card (U x) := by
  simpa using (Fintype.card_congr (a x).order).symm

theorem lookup (h : Listable enc a) (hv : Read enc (fun x => functions (a x) (b x)) v)
    (hi : Read enc a i) : Read enc (fun x => b x (i x)) (fun x => v x (i x)) := by
  have ht := hv.build.congr (fun x => function_code (a x) (b x) (v x))
  apply (Builds.atPosition _ ht _ (listed h hi)).congr
  intro x
  exact congrArg (fun j => (b x j).name (v x j)) ((a x).order.symm_apply_apply (i x))

theorem tabulate (h : Listable enc a)
    (hv : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (i : ∀ y, U (r y)),
      Computes code (fun y => enc (r y)) → Read code (fun y => a (r y)) i →
      Read code (fun y => b (r y) (i y)) (fun y => v (r y) (i y))) :
    Read enc (fun x => functions (a x) (b x)) v := by
  let n := fun x => (a x).entries.length
  have p : Computes (atIndex enc n) (fun y => enc y.1) := Builds.base _ _
  have k := hv Sigma.fst _ p (at_slot (h.read Sigma.fst p) (fun y => y.2) (Unary.index enc n))
  exact (Builds.collect_vector (fun x i =>
    (b x ((a x).order.symm i)).name (v x ((a x).order.symm i))) h.count k).congr
    (fun x => (function_code _ _ _).symm)

theorem sum [∀ x, Fintype (U x)] (h : Listable enc a) {f : ∀ x, U x → ℤ}
    (hf : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (i : ∀ y, U (r y)),
      Computes code (fun y => enc (r y)) → Read code (fun y => a (r y)) i →
      Signed false (fun _ => True) code (fun y => f (r y) (i y))) :
    Signed false (fun _ => True) enc (fun x => ∑ i, f x i) := by
  let n := fun x => (a x).entries.length
  have p : Computes (atIndex enc n) (fun y => enc y.1) := Builds.base _ _
  have k := hf Sigma.fst _ p (at_slot (h.read Sigma.fst p) (fun y => y.2) (Unary.index enc n))
  exact (Signed.sum (fun x i => f x ((a x).order.symm i)) h.count k).cong
    fun x => (a x).order.symm.sum_comp (f x)

end Holant.Oracle.Book
