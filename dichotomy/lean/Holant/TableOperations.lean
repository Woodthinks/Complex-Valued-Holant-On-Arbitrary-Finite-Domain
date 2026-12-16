import Holant.TableAccess
import Holant.Leverrier

/-! Uniform integral matrix operations for tables of polynomial order. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Access

open Holant.Leverrier
variable {X : Type} {ε : Bool} {ok : Answer → Prop} {enc : X → Word}
  {n : X → ℕ} {A : Type} [CommRing A] {d : ℕ} {B : Frame d A}
  {M N : (x : X) → Matrix (Fin (n x)) (Fin (n x)) A}

theorem unit (enc : X → Word) (B : Frame d A) (n : X → ℕ) :
    Access ε ok enc B (n := n) (fun _ => 1) := by
  intro Y code a i j _ hi hj
  have e := (hi.eq hj).iff (Q := fun y => i y = j y) fun _ => Fin.ext_iff.symm
  exact (e.element (.const code B 1) (.const code B 0)).cong fun _ => (Matrix.one_apply).symm

set_option maxHeartbeats 650000 in
theorem mul (hn : Unary ε ok enc n) (h : Access ε ok enc B M) (g : Access ε ok enc B N) :
    Access ε ok enc B (fun x => M x * N x) := by
  intro Y code a i j ha hi hj
  let m := fun y : Y => n (a y)
  have hk := Unary.index (ε := ε) (ok := ok) code m
  have e := ha.atBase m
  have r := h (fun z : Range m => a z.1) (fun z => i z.1) Sigma.snd e (hi.atBase m) hk
  have s := g (fun z : Range m => a z.1) Sigma.snd (fun z => j z.1) e hk (hj.atBase m)
  simp only [Matrix.mul_apply]
  exact Element.sum (fun y k => M (a y) (i y) k * N (a y) k (j y)) (hn.read a ha) (r.mul s)

theorem trace (hn : Unary ε ok enc n) (h : Access ε ok enc B M) :
    Element ε ok enc B (fun x => Matrix.trace (M x)) :=
  Element.sum (fun x i => M x i i) hn
    (h Sigma.fst Sigma.snd Sigma.snd (Builds.base enc n) (Unary.index enc n) (Unary.index enc n))

set_option maxHeartbeats 800000 in
theorem next {k : X → ℕ} (hk : Unary ε ok enc k)
    (hn : Unary ε ok enc n) (h : Access ε ok enc B M) (g : Access ε ok enc B N) :
    Access ε ok enc B (fun x => Matrix.trace (M x * N x) • (1 : Matrix _ _ A) -
      (((k x+1 : ℕ) : A)) • (M x * N x)) := by
  intro Y code a i j ha hi hj
  have u : Access ε ok enc B (fun x => M x * N x) := mul hn h g
  have z := ((trace (M := fun x => M x * N x) hn u).read a ha).mul (unit enc B n a i j ha hi hj)
  have v := (u a i j ha hi hj).nsmul (((hk.read a ha).add (.const code 1)).binary)
  exact (z.sub v).cong fun y => by
    simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,nsmul_eq_mul]

theorem uniform (hn : Unary ε ok enc n) (h : Access ε ok enc B M) :
    ∃ k : X → ℕ, PolyCost (fun x => (enc x).length) k ∧
      ∀ x i j, width B (M x i j) ≤ k x := by
  let m := fun z : Range n => n z.1
  have u := h (fun z : Range m => z.1.1) (fun z => z.1.2) (fun z => z.2)
    ((Builds.base enc n).atBase m) ((Unary.index enc n).atBase m) (Unary.index _ m)
  obtain ⟨p,hp⟩ := u.magnitude.size.size
  let len := fun x => (enc x).length
  have c := PolyCost.const len
  have lim := (((c 2).mul (PolyCost.identity len)).add (c 1)).add hn.size
  have lim' := (((c 2).mul lim).add (c 1)).add hn.size
  refine ⟨fun x => p.eval (2*(2*len x+1+n x)+1+n x),lim'.trans ⟨p,fun _ => le_rfl⟩,?_⟩
  intro x i j
  refine (hp ⟨⟨x,i⟩,j⟩).trans (p.eval_mono ?_)
  simp only [atIndex,Encoding.push_length,Encoding.unary,List.length_replicate,len]
  have hj : j.val < n x := j.isLt
  omega

end Holant.Oracle.Access
