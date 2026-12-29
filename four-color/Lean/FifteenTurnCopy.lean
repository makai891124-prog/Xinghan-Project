import FifteenTurnRoute

/-!
任意达到最坏平均开销下界的五问清单，前三次及第四次观察都与某坐标架相同。第五问后全空。询问内容也就受到成本的反向限制。
-/
namespace Xinghan.Marked.Listen.Hear.Census.Turn

open Faces Q Tree Mean Floor
variable {e t a b c : Border} {i j n m k : Nat} {l r : Path} {L R : Cycle} {v w : Face}
variable {f g : List Frame}
variable {X Y Z : Crowd} {d : Nat}

def GoodForm (L : Cycle) := ∀ l∈L,Good l ∧ ∃ s,Shares l (chart s)

theorem empty_last (h : Good l) (X : Crowd) : left X l=0 := by
  have vanish (i : Nat) (u : i<31) : dark l i=false := by
    obtain ⟨x,p,g⟩ := Census.actual u
    rw [Bool.eq_false_iff]
    intro z
    have k := constant_on h.2 (dark_iff.mp z)
    rw [← g] at k
    exact (detected _).mp ⟨_,displays p⟩ k
  have t (n : Nat) (a : n≤31) : tally X (dark l) n=0 := by
    induction n with
    | zero => rfl
    | succ m ih => simp [tally,vanish m (by omega),ih (by omega)]
  exact t _ (Nat.le_refl _)

theorem equal_record (h : Good l) (p : Good r) (s : Shares l r) (n : Nat) (X : Crowd) :
    left X (l.take n)=left X (r.take n) := by
  by_cases t : n≤4
  · have a := congrArg (List.take n) s
    simp only [List.take_take,Nat.min_eq_left t] at a
    rw [a]
  have := h.1
  have := p.1
  rw [List.take_of_length_le (by omega : l.length≤n),List.take_of_length_le (by omega : r.length≤n),
      empty_last h,empty_last p]

theorem copy_list (u : GoodForm L) : ∃ R,Compatible R ∧ R.length=L.length ∧
    ∀ d X Y,Agree d L X Y ↔ Agree d R X Y := by
  induction L with
  | nil => exact ⟨[],by simp [Compatible],rfl,fun _ _ _ => Iff.rfl⟩
  | cons l L ih =>
    obtain ⟨R,p,q,t⟩ := ih (fun _ z => u _ (List.mem_cons_of_mem _ z))
    obtain ⟨h,s,a⟩ := u _ List.mem_cons_self
    refine ⟨chart s::R,?_,by simp [q],?_⟩
    · intro r v
      rcases List.mem_cons.mp v with rfl|z
      · exact ⟨s,rfl⟩
      exact p _ z
    intro d X Y
    have k : (∀ n,left X (l.take n)%d=left Y (l.take n)%d) ↔
        (∀ n,left X ((chart s).take n)%d=left Y ((chart s).take n)%d) := by
      simp only [equal_record h (real_frame s) a]
    have b := t d X Y
    simp only [Agree,List.forall_mem_cons] at b ⊢
    rw [k]
    grind

theorem extreme (v : Valid L) (h : Safe L) : GoodForm L :=
  fun _ p => ⟨v _ p,necessary_form v h p⟩

theorem hidden_all (u : GoodForm L) (X : Crowd) (z : k*6%d=0) :
    Agree d L X (addLayer X k) := by
  obtain ⟨R,r,_,a⟩ := copy_list u
  exact (a _ _ _).mpr (hidden z r X)

theorem rigid_width (u : GoodForm L) (z : Large X) (p : Pins 0 X L) : 9≤L.length := by
  obtain ⟨R,r,m,a⟩ := copy_list u
  rw [← m]
  exact exact_lower22 r z (fun Y h => p _ ((a _ _ _).mpr h))

end Xinghan.Marked.Listen.Hear.Census.Turn
