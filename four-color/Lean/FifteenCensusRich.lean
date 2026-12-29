import FifteenCensusTranslate

/-!
整数情形在边缘输入上可能极早停。若每格人数都足够多，任何少于八轮的清单都无法单独确定这一份输入。下界不要求提前承诺清单。
-/
namespace Xinghan.Marked.Listen.Hear.Census

open Faces
variable {n m k i j a b d : Nat} {l L T : List Border}
variable {P R : List (List Border)} {e : Border} {F G : Paint}
variable {X Y : Crowd} {p q : Nat → Bool}

def roomSize : Nat := 32^16

def Rich (X : Crowd) := ∀ i<31,roomSize≤X i

def move (X Y Z : Crowd) := fun i => X i+Y i-Z i

theorem also (u : ∀ i<n,X i=Y i) (p : Nat → Bool) :
    tally X p n=tally Y p n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tally,tally,ih (fun i a => u i (by omega)),u _ (by omega)]

theorem change_exact {Z : Crowd} (u : Rich X) (v : ∀ i<31,Z i<roomSize)
    (h : left Y l=left Z l) : left X l=left (move X Y Z) l := by
  have r : left (plus (move X Y Z) Z) l=left (plus X Y) l := by
    apply also
    intro i f
    have := u i f
    have := v i f
    unfold plus move
    omega
  rw [join,join,h] at r
  omega

theorem adaptive_exact (w : Rich X) (h : Pins 0 X P) : 8≤P.length := by
  obtain ⟨R,r,s,u⟩ := shortened P
  have t : Identifies (form R) roomSize := by
    intro Y Z _ v a
    have g : same 0 (rows R) Y Z := by
      intro l q
      rw [line (s:=rows R) (f:=left Y) (g:=left Z) a l q]
    have e := u _ _ _ (outline s g)
    simp only [Agree,Nat.mod_zero] at e
    have k : Agree 0 P X (move X Y Z) :=
      ⟨by simp only [Nat.mod_zero,change_exact w v e.1],fun l b n => by
        simp only [Nat.mod_zero,change_exact w v (e.2 _ b n)]⟩
    intro i f
    have m := h _ k i f
    have := w i f
    have := v i f
    simp only [Nat.mod_zero,move] at m
    omega
  have k := capacity (b:=roomSize) (k:=1+4*R.length) (a:=32*roomSize)
    (by decide) _ (exact_width (by decide)) t
  apply Classical.byContradiction
  intro f
  have v := Nat.pow_le_pow_right (by decide : 0<32*roomSize)
    (show 1+4*R.length≤29 by omega)
  exact Nat.not_lt_of_ge (Nat.le_trans k v) (by decide)

theorem worst_path :
    ∃ X : Crowd,∀ P,Pins 0 X P → proper P → 8≤P.length ∧ 1144≤bill P := by
  refine ⟨fun _ => roomSize,?_⟩
  intro P a v
  have k := adaptive_exact (fun _ _ => Nat.le_refl _) a
  have := base_cost v
  exact ⟨k,by omega⟩

end Xinghan.Marked.Listen.Hear.Census
