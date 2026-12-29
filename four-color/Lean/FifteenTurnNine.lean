import FifteenTurnViews

/-!
对每个能普遍恢复的非平凡模数，旋转这种问序至少九轮。整数下对每格都足够大的指定人群也一样。
-/
namespace Xinghan.Marked.Listen.Hear.Census.Turn

open Faces Q Tree Mean Floor
variable {e t a b c : Border} {i j n m k : Nat} {l r : Path} {L R : Cycle} {v w : Face}
variable {f g : List Frame}
variable {X Y Z : Crowd} {d : Nat}

def deepSize : Nat := 32^31
def Large (X : Crowd) := ∀ i<31,deepSize≤X i

theorem reset (u : Large X) (v : ∀ i<31,Z i<deepSize)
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

theorem exact_lower22 (h : Compatible L) (w : Large X) (p : Pins 0 X L) : 9≤L.length := by
  have t : Identifies (snap L 0) deepSize := by
    intro Y Z _ v a
    have e := summary_all h (.inl rfl) a
    simp only [Agree,Nat.mod_zero] at e
    have k : Agree 0 L X (move X Y Z) :=
      ⟨by simp only [Nat.mod_zero,reset w v e.1],fun l b n => by
        simp only [Nat.mod_zero,reset w v (e.2 _ b n)]⟩
    intro i f
    have m := p _ k i f
    have := w i f
    have := v i f
    simp only [Nat.mod_zero,move] at m
    omega
  have r (Y : Crowd) (b : ∀ i<31,Y i<deepSize) :
      (snap L 0 Y).length=22+L.length ∧ ∀ i∈snap L 0 Y,i<32*deepSize := by
    refine ⟨reduced_length ..,?_⟩
    intro i k
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp k
    rw [Nat.mod_zero]
    exact Nat.lt_of_le_of_lt (Census.cover b) (by decide)
  have k := capacity (b:=deepSize) (by decide) _ r t
  apply Classical.byContradiction
  intro f
  have v := Nat.pow_le_pow_right (by decide : 0<32*deepSize)
    (show 22+L.length≤30 by omega)
  exact Nat.not_lt_of_ge (Nat.le_trans k v) (by decide)

theorem escape (c : Compatible L) (h : Reads d L) (u : 0<d) : d%2=1 := by
  by_cases t : d%2=1
  · exact t
  have k : proper L := by
    intro l a
    obtain ⟨s,rfl⟩ := c _ a
    exact (real_frame s).2
  have r : Reads 2 L := by
    have q : d=d/2*2 := by omega
    exact reduce_mod (k:=d/2) (by omega) (by rwa [← q])
  obtain ⟨l,q,v⟩ := exceptional k r
  obtain ⟨s,rfl⟩ := c _ q
  rw [cost_frame] at v
  omega

theorem means_nine (c : Compatible L) (h : Reads d L) (u : d≠1) : 9≤L.length := by
  by_cases zero : d=0
  · subst d
    exact exact_lower22 c (X:=fun _ => deepSize) (fun _ _ => Nat.le_refl _) (h _)
  have a : 1<d := by omega
  have z : Identifies (snap L d) d := by
    intro X Y x y b i v
    have k := h X Y (summary_all c (.inr (escape c h (by omega))) b) i v
    rwa [Nat.mod_eq_of_lt (x _ v),Nat.mod_eq_of_lt (y _ v)] at k
  have s (X : Crowd) (_ : ∀ i<31,X i<d) :
      (snap L d X).length=22+L.length ∧ ∀ i∈snap L d X,i<d := by
    refine ⟨reduced_length ..,?_⟩
    intro i g
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp g
    exact Nat.mod_lt _ (by omega)
  have k := capacity (by omega : 0<d) _ s z
  apply Classical.byContradiction
  intro v
  exact Nat.not_lt_of_ge k (Nat.pow_lt_pow_right a (by omega))

end Xinghan.Marked.Listen.Hear.Census.Turn
