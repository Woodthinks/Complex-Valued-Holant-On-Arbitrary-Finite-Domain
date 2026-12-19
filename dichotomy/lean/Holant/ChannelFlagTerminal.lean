import Holant.ChannelFlagWeight

/-!
# Exact endpoint at a fixed block structure

The signed local inequalities are tested in every block-preserving
physical basis. At a terminal input all accessible physical weights
are constant on each block and every active coefficient has weight
zero. No closure over a larger field is used in this assertion.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Physical

open Module Finset Fiber
open scoped Classical

variable {K D C W : Type} {I : W → Type} [Field K] [Fintype D] [DecidableEq D]
  [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  (pin : (Σ v, I v) ≃ C × Bool) (p : C → D → D)


abbrev Group (K C D : Type) [Field K] [Fintype D] [DecidableEq D] :=
  C → (Matrix D D K)ˣ

def Respects (g : Group K C D) : Prop := ∀ c, Preserves (p c) (g c)

def Scalar (w : C → D → ℝ) : Prop := ∀ c i j, p c i = p c j → w c i = w c j

def Terminal (f : Input K D I) : Prop :=
  ∀ g : Group K C D, Respects p g →
    ∀ w, Safe pin (Many.Local.act pin g f) w →
      Scalar p w ∧ Fixed pin (Many.Local.act pin g f) w

omit [Fintype D] [DecidableEq D] [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)] in
theorem has_home (a : C × D) : ∃ v j, home pin v j = a := by
  obtain ⟨⟨v,i⟩,h⟩ := pin.surjective (a.1,false)
  exact ⟨v,(i,a.2),Prod.ext (congrArg (@Prod.fst C Bool) h) rfl⟩

variable (f : Input K D I) (y : Tuple K (Family K p)) (b : Frames K (Family K p))

theorem scalar_read (h : ¬ Program.Split (patch pin p f) y) : Scalar p (read p y b) := by
  obtain ⟨w,hw⟩ := Program.scalar_heights h
  have e (a : C × D) (u : Family K p a) (hu : u ≠ 0) : (y a).ht u = w a := by
    obtain ⟨v,j,rfl⟩ := has_home pin a
    exact hw v j u hu
  have t (c : C) (i : D) : read p y b c i = w (c,p c i) := by
    obtain ⟨j,hj⟩ := cover K (p c) i
    exact (congrArg (read p y b c) hj.symm).trans
      ((read_coord p y b c _ j).trans (e _ _ ((b (c,p c i)).ne_zero j)))
  intro c i j h
  rw [t,t,h]

theorem split_read (h : Program.Split (patch pin p f) y) (hb : Fits y b) :
    ¬ Scalar p (read p y b) := by
  rintro hs
  obtain ⟨v,j,u,z,hu,hz,lt⟩ := h
  let a := (patch pin p f v).edge j
  obtain ⟨i,_,hi⟩ := (hb a).attains hu
  obtain ⟨k,_,hk⟩ := (hb a).attains hz
  have he := hs a.1 (coord K (p a.1) a.2 i) (coord K (p a.1) a.2 k)
    ((label K _ _ _).trans (label K _ _ _).symm)
  rw [read_coord,read_coord] at he
  exact lt.ne (hi.trans (he.trans hk.symm))

variable [Fintype C]

theorem terminal (h : Program.Rigid (patch pin p f)) : Terminal pin p f := by
  intro g hg w hw
  obtain ⟨b,rfl⟩ := available p g hg
  obtain ⟨a,ha,hbox⟩ := shrink w
  obtain ⟨x,hb,he⟩ := induce p b hbox
  have hx : Program.admissible (patch pin p f) x := by
    apply (safe_iff pin p f x b hb).mpr
    rw [he]
    intro v r hr
    rw [degree_scale]
    exact mul_nonpos_of_nonneg_of_nonpos ha.le (hw v r hr)
  have ns := scalar_read pin p f x b (h.1 x hx)
  rw [he] at ns
  constructor
  · exact fun c i j e => mul_left_cancel₀ ha.ne' (ns c i j e)
  · intro v r hr
    obtain ⟨t,z,rfl⟩ := word_surjective K pin p v r
    have eq := h.fixed hx v (localFrame pin p f b v) t z ((enabled pin p f b v t z).mpr hr)
    have h₀ := (degree_eq pin p f x b v t z).trans eq
    rw [he,degree_scale] at h₀
    exact (mul_eq_zero.mp h₀).resolve_left ha.ne'


end Physical

end Holant.Channel.Filtration