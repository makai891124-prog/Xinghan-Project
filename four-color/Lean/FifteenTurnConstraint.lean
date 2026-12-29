import FifteenTurnCopy

/-!
双重最优的通用下界。对所有有效五问清单都成立，无需事先要求从同一问序旋转得到。达到最低风险后，任一初值的模二、模三观察都不可能再唯一。
-/
namespace Xinghan.Marked.Listen.Hear.Census.Turn

open Faces Q Tree Mean Floor
variable {e t a b c : Border} {i j n m k : Nat} {l r : Path} {L R : Cycle} {v w : Face}
variable {f g : List Frame}
variable {X Y Z : Crowd} {d : Nat}

def DualUse (n : Nat) (L : Cycle) :=
  Valid L ∧ Safe L ∧ ∀ X,Window.Protects 0 n X L

theorem forced_length (u : GoodForm L) (z : Large X)
    (p : Window.Safe 0 X (n+1) L) : 8*(n+1)+1≤L.length := by
  induction n generalizing L with
  | zero => exact rigid_width u z (Window.tight (Window.last p)).2
  | succ n ih =>
    obtain ⟨P,e,S,rfl,b,c⟩ := Window.must_cut p
    have g : GoodForm (P++[e]) := by
      intro l a
      apply u
      simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at a ⊢
      exact a.elim .inl (fun t => .inr (.inl t))
    have k := rigid_width g z b
    have t := ih (fun _ a => u _ (List.mem_append_right _ a)) c
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.mul_succ] at k t ⊢
    omega

theorem any_paths (w : DualUse n L) : count false n≤L.length := by
  obtain ⟨a,b,c⟩ := w
  have m := multiple a b
  have t := forced_length (extreme a b) (X:=fun _ => deepSize)
    (fun _ _ => Nat.le_refl _) (n:=n) (Window.observed.mpr (c _))
  simp only [count,Bool.false_eq_true,false_and,ite_false]
  omega

theorem universal (n : Nat) :
    DualUse n (canvas (schedule false n)) ∧
    (canvas (schedule false n)).length=count false n ∧
    ∀ L,DualUse n L → count false n≤L.length := by
  obtain ⟨v,h,_,_,_⟩ := sharp false n
  exact ⟨⟨v,h.2.1,h.2.2⟩,by rw [canvas,List.length_map,(dual_control false n).2.1],
    fun _ => any_paths⟩

theorem blind_if (a : 0<d) (h : 1<pieces d) (v : Valid L) (u : Safe L) (X : Crowd) :
    ¬Pins d X L := by
  intro p
  have eq (i : Nat) : Matches d X (addLayer X (pace d*i)) :=
    p _ (hidden_all (extreme v u) _ (placement i d))
  have z : (0:Nat)=1 := apart a (by omega) h (fun i t => ((eq 0) _ t).symm.trans ((eq 1) _ t))
  contradiction

theorem unique (v : Armed L) (w : Compatible L) (u : 0<d) (h : pieces d=1) : Reads d L := by
  intro X Y a
  obtain ⟨i,b,t⟩ := translates u v w a
  have z : i=0 := by omega
  subst i
  simpa [Matches,addLayer,plus,scale] using t

theorem residue_law (a : 0<d) :
    (pieces d=1 → Reads d (canvas dawn) ∧ Reads d (canvas dusk)) ∧
    (1<pieces d → ∀ L,Valid L → Safe L → ∀ X,¬Pins d X L) :=
  ⟨fun h => ⟨unique dawn_armed (fits _) a h,unique dusk_armed (fits _) a h⟩,
    fun h _ v w => blind_if a h v w⟩

theorem frame_limit (u : 0<d) :
    (∃ L,Compatible L ∧ Reads d L) ↔ pieces d=1 := by
  refine ⟨?_,fun h => ⟨_,fits dawn,unique dawn_armed (fits _) u h⟩⟩
  rintro ⟨L,v,w⟩
  have h := size_pos d
  apply Classical.byContradiction
  intro a
  let X : Crowd := fun _ => 0
  have t (i : Nat) : Matches d X (addLayer X (pace d*i)) := w _ _ (hidden (placement ..) v X)
  have z : (0:Nat)=1 := apart u (by omega) (by omega : 1<pieces d)
    (fun _ b => ((t 0) _ b).symm.trans ((t 1) _ b))
  contradiction

end Xinghan.Marked.Listen.Hear.Census.Turn
