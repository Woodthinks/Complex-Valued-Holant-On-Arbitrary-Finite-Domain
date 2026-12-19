import Holant.MachineTM2Step
import Holant.MachineQuery

/-! Relocating and calling a timed TM2 program inside the stack DSL. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.TM
open Turing
variable {K L S : Type} [Fintype K] [Fintype L] [Fintype S] [DecidableEq K]
variable (p : L → Command K L S) (r : K → ℕ) (l : L) (v₀ : S)
variable (ε : Bool) (A : Answer) (s : Store)

def cost : ℕ := ∑ a, steps (p a)

theorem simulate (hr : Function.Injective r) {n : ℕ} {x y : Config K L S}
    (e : (fun c : Option (Config K L S) => c.bind (TM2.step p))^[n] (some x) = some y) :
    ∃ m ≤ n * cost p, (program p r l v₀ ε).Path A (target p x) (load r s x.stk)
      (target p y) (load r s y.stk) m := by
  induction n generalizing x with
  | zero =>
    have h : x = y := Option.some.inj e
    subst y
    exact ⟨0,Nat.zero_le _,.nil⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply] at e
    obtain ⟨a,v,t⟩ := x
    cases a with
    | none =>
      have he : (fun c : Option (Config K L S) => c.bind (TM2.step p))^[n] (none : Option (Config K L S)) = none :=
        Function.iterate_fixed rfl _
      have hz := he.symm.trans e
      cases hz
    | some a =>
      obtain ⟨u,hu,h⟩ := segment p r l v₀ ε A s hr _ (root p a) v t
      obtain ⟨w,hw,g⟩ := ih (x := TM2.stepAux (p a) v t) e
      have hb : steps (p a) ≤ cost p :=
        Finset.single_le_sum (f := fun j => steps (p j)) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ a)
      exact ⟨u+w,by rw [Nat.succ_mul];omega,h.trans g⟩

omit [Fintype K] in
theorem load_word {r : K → ℕ} {k : ℕ} (hr : Function.Injective r)
    (ge : ∀ i, k ≤ r i) (hs : Fresh s k) (i : K) (w : Word) :
    load r s (Function.update (fun _ => []) i w) = s.put (r i) w := by
  rw [← load_update hr]
  suffices h : load r s (fun _ => []) = s by rw [h]
  funext j
  by_cases h : ∃ a, r a = j
  · obtain ⟨a,rfl⟩ := h
    rw [load_at hr,hs _ (ge a)]
  rw [load,dite_eq_right h]

abbrev Packed (i : K) (w : Word) : K → Word := Function.update (fun _ => []) i w

def Executes (a b : K) (x y : Word) (t : ℕ) : Prop :=
  ∃ n ≤ t, (fun c : Option (Config K L S) => c.bind (TM2.step p))^[n]
    (some (⟨some l,v₀,Packed a x⟩ : Config K L S)) = some ⟨none,v₀,Packed b y⟩

theorem call {a b : K} {x y : Word} {t i j k : ℕ} {r : K → ℕ}
    (hr : Function.Injective r) (ge : ∀ u, k < r u) (hi : i < k) (hj : j < k)
    (hs : Fresh s k) (hx : s i = x) (run : Executes p l v₀ a b x y t) :
    (((Program.copy i (r a) k).seq (program p r l v₀ ε)).seq (Program.move (r b) j k)).Exec
      A s (s.put j (y ++ s j)) (7*x.length + 2 + t * cost p + (6*y.length + 2)) := by
  obtain ⟨n,hn,h⟩ := run
  obtain ⟨m,hm,u⟩ := simulate p r l v₀ ε A s hr h
  change (program p r l v₀ ε).Run A (load r s (Packed a x)) (load r s (Packed b y)) m at u
  rw [load_word s hr (fun z => (ge z).le) hs,load_word s hr (fun z => (ge z).le) hs] at u
  have ha := ge a
  have hb := ge b
  have left := Program.copy_run (ε := ε) (A := A) (i := i) (j := r a) (by omega)
    (by omega) ha.ne hs.get
  rw [hx,hs _ ha.le,List.append_nil] at left
  have right := Program.move_run (ε := ε) (A := A) (j := j) (by omega) hb.ne
    (by omega) (hs _ hb.le) hs.get y
  exact (left.exec.seq (u.exec.mono (hm.trans (Nat.mul_le_mul_right _ hn)))).seq right.exec

theorem polynomial {X : Type} (f : X → ℕ) (u : Polynomial ℕ) :
    PolyCost f (fun x => u.eval (f x)) := by
  induction u using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact hp.add hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact ⟨⟨c,n⟩,fun x => Nat.mul_le_mul_left c
      (Nat.pow_le_pow_left (Nat.le_succ (f x)) n)⟩

theorem builds {X : Type} {enc out : X → Word} {ok : Answer → Prop}
    (a b : K) (t : Polynomial ℕ)
    (run : ∀ x, Executes p l v₀ a b (enc x) (out x) (t.eval (enc x).length))
    (len : PolyCost (fun x => (enc x).length) (fun x => (out x).length)) :
    Builds ε ok enc out := by
  let f := fun x => (enc x).length
  have c := ((((PolyCost.const f 7).mul (PolyCost.identity f)).add (PolyCost.const f 2)).add
    ((polynomial f t).mul (PolyCost.const f (cost p)))).add
      (((PolyCost.const f 6).mul len).add (PolyCost.const f 2))
  obtain ⟨d,hd⟩ := c
  obtain ⟨w,hw⟩ := len
  intro i j k _ hi hj
  let r := fun a : K => k + 1 + ((Fintype.equivFin K) a).val
  have hr : Function.Injective r := by
    intro a b e
    exact (Fintype.equivFin K).injective (Fin.ext (Nat.add_left_cancel e))
  have ge (u : K) : k < r u := by unfold r; omega
  refine ⟨((Program.copy i (r a) k).seq (program p r l v₀ ε)).seq (Program.move (r b) j k),
    w.plus d,fun x => ⟨(hw x).trans (w.le_left d _),?_⟩⟩
  intro A _ s hs g
  exact (call p l v₀ ε A s hr ge hi hj g hs (run x)).mono ((hd x).trans (w.le_right d _))

end Holant.Oracle.TM
