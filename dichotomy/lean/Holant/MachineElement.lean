import Holant.MachineInteger
import Holant.Reconstruction

/-!
# A fixed finite free algebra over the integers

The structure constants in the chosen basis are fixed integers. Ring
operations are compiled coordinatewise. The sum of absolute coordinates
controls both the tape length and the size of a product, and recovers a
natural multiplier of a nonzero element.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle
open Holant.Encoding (push push_length vector pack)
open Holant.Reconstruction (weight weight_nonneg weight_mul weight_smul coeff_le)

variable {X : Type} {ε : Bool} {ok : Answer → Prop} {enc : X → Word}

theorem Builds.component {d : ℕ} (f : X → Fin d → Word)
    (h : Builds ε ok enc (fun x => vector (f x))) (i : Fin d) :
    Builds ε ok enc (fun x => f x i) := by
  induction d with
  | zero => exact i.elim0
  | succ d ih =>
    have pair : Builds ε ok enc
        (fun x => push (f x 0) (vector (fun j : Fin d => f x j.succ))) := by
      apply h.congr
      intro x
      simp [vector,List.ofFn_succ,pack]
    exact Fin.cases pair.fst (fun j => ih (fun x i => f x i.succ) pair.snd j) i

theorem vector_size {d k : ℕ} (f : Fin d → Word) (h : ∀ i, (f i).length ≤ k) :
    (vector f).length ≤ d * (2*k+1) := by
  induction d with
  | zero => simp [vector,pack]
  | succ d ih =>
    have e := ih (fun i => f i.succ) (fun i => h i.succ)
    have h₀ := h 0
    rw [show vector f = push (f 0) (vector (fun i => f i.succ)) by
      simp [vector,List.ofFn_succ,pack],push_length,Nat.succ_mul d]
    omega

variable {A : Type} [CommRing A] {d : ℕ}
abbrev Frame (d : ℕ) (A : Type) [CommRing A] := Module.Basis (Fin d) ℤ A

/-- Uniformly available signed coordinates in a fixed integral basis. -/
def Element (ε : Bool) (ok : Answer → Prop) (enc : X → Word) (B : Frame d A)
    (f : X → A) : Prop := ∀ i, Signed ε ok enc (fun x => B.repr (f x) i)

def mass (B : Frame d A) (z : A) := (weight B z).toNat

theorem mass_val (B : Frame d A) (z : A) : (mass B z : ℤ) = weight B z :=
  Int.toNat_of_nonneg (weight_nonneg B z)

theorem coeff_bound (B : Frame d A) (z : A) (i : Fin d) :
    (B.repr z i).natAbs ≤ mass B z := by
  apply Int.ofNat_le.mp
  simpa only [Int.natCast_natAbs,mass_val] using coeff_le B z i

theorem mass_zero_iff (B : Frame d A) (z : A) : mass B z = 0 ↔ z = 0 := by
  constructor
  · intro h
    apply B.repr.injective
    ext i
    rw [map_zero,Finsupp.zero_apply]
    exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero ((coeff_bound B z i).trans h.le))
  · rintro rfl
    simp [mass,weight]

def scale (B : Frame d A) :=
  Finset.univ.sup fun p : Fin d × Fin d => mass B (B p.1 * B p.2)

theorem mass_product (B : Frame d A) (u v : A) :
    mass B (u*v) ≤ mass B u * mass B v * scale B := by
  have h (i j : Fin d) : weight B (B i * B j) ≤ (scale B : ℤ) := by
    let c := fun p : Fin d × Fin d => mass B (B p.1 * B p.2)
    have hsup : c (i,j) ≤ Finset.univ.sup c := Finset.le_sup (f := c) (Finset.mem_univ (i,j))
    rw [← mass_val]
    exact Int.ofNat_le.mpr hsup
  apply Int.ofNat_le.mp
  rw [Int.natCast_mul,Int.natCast_mul,mass_val,mass_val,mass_val]
  exact weight_mul B h _ _

theorem mass_multiple (B : Frame d A) (u : A) (k : ℕ) : mass B (k • u) = k * mass B u := by
  apply Int.ofNat_inj.mp
  rw [Int.natCast_mul,mass_val,mass_val,← Nat.cast_smul_eq_nsmul ℤ k u,weight_smul]
  simp

def write (B : Frame d A) (z : A) := vector (fun i => Signed.code (B.repr z i))

theorem write_length (B : Frame d A) (z : A) :
    (write B z).length ≤ d * (2*(3*(mass B z).bits.length+1)+1) := by
  apply vector_size
  intro i
  have e := coeff_bound B z i
  have p := Binary.size_mono (show (B.repr z i).toNat ≤ mass B z by omega)
  have n := Binary.size_mono (show (-B.repr z i).toNat ≤ mass B z by omega)
  rw [Signed.code,push_length]
  omega

namespace Element
variable {B : Frame d A} {f g : X → A}

theorem cong (h : Element ε ok enc B f) (e : ∀ x, f x = g x) : Element ε ok enc B g :=
  funext e ▸ h

theorem const (enc : X → Word) (B : Frame d A) (a : A) :
    Element ε ok enc B (fun _ => a) := fun _ => Signed.const _ _

theorem read {Y : Type} {code : Y → Word} (h : Element ε ok enc B f)
    (a : Y → X) (ha : Builds ε ok code (fun y => enc (a y))) :
    Element ε ok code B (fun y => f (a y)) := fun i => (h i).read a ha

theorem build (h : Element ε ok enc B f) :
    Builds ε ok enc (fun x => write B (f x)) :=
  Builds.vectorize _ (fun i => (h i).build)

theorem parse (h : Builds ε ok enc (fun x => write B (f x))) :
    Element ε ok enc B f := fun i => Signed.obtain_code
      (h.component (fun x j => Signed.code (B.repr (f x) j)) i)

theorem add (h : Element ε ok enc B f) (h' : Element ε ok enc B g) :
    Element ε ok enc B (fun x => f x + g x) :=
  fun i => ((h i).add (h' i)).cong (fun _ => by simp)

theorem sub (h : Element ε ok enc B f) (h' : Element ε ok enc B g) :
    Element ε ok enc B (fun x => f x - g x) :=
  fun i => ((h i).sub (h' i)).cong (fun _ => by simp)

theorem neg (h : Element ε ok enc B f) : Element ε ok enc B (fun x => -f x) :=
  fun i => (h i).neg.cong (fun _ => by simp)

theorem int_smul {k : X → ℤ} (h : Element ε ok enc B f) (hk : Signed ε ok enc k) :
    Element ε ok enc B (fun x => k x • f x) :=
  fun i => (hk.mul (h i)).cong (fun _ => by rw [map_smul,Finsupp.smul_apply]; simp)

theorem nsmul {k : X → ℕ} (h : Element ε ok enc B f) (hk : Binary ε ok enc k) :
    Element ε ok enc B (fun x => k x • f x) :=
  (h.int_smul hk.signed).cong (fun _ => by simp)

theorem sum {n : X → ℕ} (f : (x : X) → Fin (n x) → A)
    (hn : Unary ε ok enc n) (hf : Element ε ok (atIndex enc n) B (fun y => f y.1 y.2)) :
    Element ε ok enc B (fun x => ∑ i, f x i) := by
  intro j
  exact (Signed.sum (fun x i => B.repr (f x i) j) hn (hf j)).cong
    (fun _ => by simp [Finsupp.finsetSum_apply])

theorem sum_fixed {I : Type} [Fintype I] {u : X → I → A}
    (h : ∀ i, Element ε ok enc B (fun x => u x i)) :
    Element ε ok enc B (fun x => ∑ i, u x i) := by
  intro j
  exact (Signed.sum_fixed (f := fun x i => B.repr (u x i) j) (fun i => h i j)).cong
    (fun _ => by simp [Finsupp.finsetSum_apply])

theorem mul (h : Element ε ok enc B f) (h' : Element ε ok enc B g) :
    Element ε ok enc B (fun x => f x * g x) := by
  have e (x : X) : (∑ i, ∑ j,
      (B.repr (f x) i * B.repr (g x) j) • (B i * B j)) = f x * g x := by
    calc
      _ = (∑ i, B.repr (f x) i • B i) * (∑ j, B.repr (g x) j • B j) := by
        rw [Finset.sum_mul_sum]
        simp only [mul_smul_comm,smul_smul,mul_comm]
      _ = _ := by rw [B.sum_repr,B.sum_repr]
  apply Element.cong _ e
  exact sum_fixed (fun i => sum_fixed (fun j => (const _ B (B i * B j)).int_smul
    ((h i).mul (h' j))))

theorem magnitude (h : Element ε ok enc B f) :
    Binary ε ok enc (fun x => mass B (f x)) := by
  have e := Signed.sum_fixed (f := fun x i => |B.repr (f x) i|)
    (fun i => (h i).absol.signed.cong (fun _ => by simp))
  exact e.1

theorem zero (h : Element ε ok enc B f) : Known ε ok enc (fun x => f x = 0) :=
  (h.magnitude.eq (.const _ 0)).iff (fun _ => mass_zero_iff _ _)

theorem eq (h : Element ε ok enc B f) (h' : Element ε ok enc B g) :
    Known ε ok enc (fun x => f x = g x) := (h.sub h').zero.iff (fun _ => sub_eq_zero)

theorem quotient {k : X → ℕ} (h : Element ε ok enc B f) (h' : Element ε ok enc B g)
    (hk : ∀ x, f x = k x • g x) (hz : ∀ x, g x ≠ 0) : Binary ε ok enc k := by
  apply (h.magnitude.div h'.magnitude).cong
  intro x
  rw [hk,mass_multiple,Nat.mul_div_cancel _ (Nat.pos_of_ne_zero
    (fun e => hz x ((mass_zero_iff B _).mp e)))]

end Element

theorem Known.element {p : X → Prop} [∀ x, Decidable (p x)]
    {B : Frame d A} {f g : X → A} (h : Known ε ok enc p)
    (hf : Element ε ok enc B f) (hg : Element ε ok enc B g) :
    Element ε ok enc B (fun x => if p x then f x else g x) := by
  intro i
  apply (h.signed (hf i) (hg i)).cong
  intro x
  dsimp only
  split <;> rfl

end Holant.Oracle
