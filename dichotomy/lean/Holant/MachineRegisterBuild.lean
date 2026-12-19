import Holant.MachineRegisterAccess
import Holant.MachineRegisterScalar

/-!
# Building the mixed Pauli frame

One table is selected for each wire, independently of its two
incidences. This construction works uniformly for arbitrary arities
bounded by w and arbitrary nonempty alphabets of size at most d.
-/

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section
namespace Holant.Quadratic.Mixed.WeylNetwork
open Oracle Oracle.Chart Oracle.Chart.Weyl
attribute [local instance] portFinite portDecidable portGroup

variable {d w n : ℕ}

def Setup.canonical {k : Type} [Field k] (A : Setup d k)
    (short : ∀ a, A.r a ≤ w) :
    A.register.Naming (Label A.register.G A.register.B) d ((d+1)^w) where
  encode := id
  decode := some
  inverse _ _ := Option.some.injEq _ _ |>.to_iff
  letters _ := Finset.univ.toList
  views _ := Finset.univ.toList
  full _ _ := Finset.mem_toList.mpr (Finset.mem_univ _)
  cover _ _ := Finset.mem_toList.mpr (Finset.mem_univ _)
  hd := A.small
  hb a := (A.bound a).trans ((Nat.pow_le_pow_left (Nat.le_succ d) _).trans
    (Nat.pow_le_pow_right (Nat.succ_pos d) (short a)))

namespace Source

variable {X : Type} {enc : X → Word} {K Ω L : X → Type}
  [∀ x, Field (K x)] [∀ x, Field (Ω x)] [∀ x, Algebra (K x) (Ω x)]
  [∀ x, Field (L x)] [∀ x, Algebra (K x) (L x)] [∀ x, Fintype (L x)]
  {e : Index K} {f : Index L} {R : ∀ x, Source (K x)}
  {p : X → ℕ} [∀ x, CharP (L x) (p x)]

structure Built (enc : X → Word) (f : Index L) (R : ∀ x, Source (K x))
    (d w : ℕ) (A : ∀ x, Setup d (L x)) : Prop where
  tables : Setup.Tables enc f A
  program : Register.Program enc f (fun x => (A x).register)
    (fun x => (A x).raw) (fun x => (A x).letters) d w
  result : ∀ x, (A x).register.value = algebraMap (K x) (L x) (R x).value

theorem Access.build (z : Access enc e R) (h : ∀ x, (R x).Valid d w (Ω x))
    (obs : Observed enc e R)
    (bound : Adequate d K Ω n) (g : Extension.Indexed enc e f)
    (hd : ∀ x, n ∣ Module.finrank (K x) (L x)) (hp : ∀ x, d < p x)
    (θ : ∀ x, L x →ₐ[K x] Ω x) :
    ∃ A : ∀ x, Setup d (L x), Built enc f R d w A := by
  obtain ⟨u,hu,fit⟩ := z.choose h obs bound g hd hp
  let A := fun x => (R x).equip (θ x) (hp x) (h x)
    (fun i => u ⟨x,i⟩) (fun i => (fit ⟨x,i⟩).2)
  have c : Setup.Tables enc f A := by
    intro Y code t i ht hi
    exact hu.read (fun y => ⟨t y,i y⟩) ((wireIndex R).call (a := t) (v := i) ht hi)
  refine ⟨A,c,c.program z.wires z.gates (fun x => (h x).short) z.arity z.endAt ?_ ?_,?_⟩
  · intro Y code t i ht hi
    exact g.embed t _ ht (z.scalar t i ht hi)
  · intro Y code t i v ht hi hv
    exact g.embed t _ ht (z.ket t i v ht hi hv)
  · intro x
    exact (R x).equip_value (θ x) (hp x) (h x) _ _

omit [∀ x, Fintype (L x)] in
theorem Built.short {A : ∀ x, Setup d (L x)} (h : Built enc f R d w A) (x : X) :
    ∀ a, (A x).r a ≤ w := h.program.short x

theorem Built.answer [∀ x, DecidableEq (L x)] {A : ∀ x, Setup d (L x)}
    (h : Built enc f R d w A) (g : f.RingOps false (fun _ => True) enc)
    (hp : ∀ x, d < p x) :
    f.Item false (fun _ => True) enc (fun x => algebraMap (K x) (L x) (R x).value) :=
  (h.program.value (fun x => (A x).canonical (h.short x)) g hp).cong h.result

end Source
end Holant.Quadratic.Mixed.WeylNetwork
