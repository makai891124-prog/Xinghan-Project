import FifteenTurnBalance

/-!
只作正旋转，三张指定单面卷的总问数加三张指定双路卷的末问出现次数永远是偶数。恰好六轮取等时这个和被迫为四十五。
-/
namespace Xinghan.Marked.Listen.Hear.Census.Turn

open Faces Q Tree Mean Floor
variable {e t a b c : Border} {i j n m k : Nat} {l r : Path} {L R : Cycle} {v w : Face}
variable {f g : List Frame}

def rightHanded (f : List Frame) := ∀ s∈f,upright s=true
def gauge (L : Cycle) :=
  due L 0+due L 3+due L 15+wait5 L 6+wait5 L 27+wait5 L 13

theorem parity (f : List Frame) :
    gauge (canvas f)%2=((f.filter (fun s => !(upright s))).length:Int)%2 := by
  induction f with
  | nil => rfl
  | cons s f ih =>
    have k : gauge (canvas (s::f))=gauge (canvas f)+signCount (chart s) := by
      simp only [canvas,gauge,due,wait5,signCount,whole,List.map_cons,List.sum_cons]
      omega
    have t := (account s).2.2.2
    rw [k,List.filter_cons]
    cases c : upright s <;> simp only [c,ite_true,ite_false,Bool.false_eq_true,Bool.not_false,
      Bool.not_true,List.length_cons,Int.natCast_add,Int.natCast_one] at t ⊢ <;> omega

theorem bounded (L : Cycle) (i : Nat) : span L+4*wait5 L i≤due L i := by
  induction L with
  | nil => exact Int.le_refl 0
  | cons l L ih =>
    have h : 1+4*late l i≤steps l i := by
      have := scope l i
      unfold late
      split <;> omega
    simp only [span,due,wait5,List.length_cons,List.map_cons,List.sum_cons,Int.natCast_add,
      Int.natCast_one] at ih ⊢
    omega

theorem once_each (h : f.length=6) (w : Safe (canvas f)) :
    ∀ i,IsPath i → wait5 (canvas f) i=1 := by
  have s : span (canvas f)=6 := by simp [span,canvas,h]
  have u (j : Nat) (a : IsPath j) : wait5 (canvas f) j≤1 := by
    have := bounded (canvas f) j
    have := (tied (valid_chart _) w).1 j a
    omega
  have z := (totals f).2.2
  unfold chains at z
  have := u 6 (by simp [IsPath])
  have := u 13 (by simp [IsPath])
  have := u 21 (by simp [IsPath])
  have := u 24 (by simp [IsPath])
  have := u 25 (by simp [IsPath])
  have := u 27 (by simp [IsPath])
  intro i a
  simp [IsPath] at a
  rcases a with rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem odd_six (h : f.length=6) (w : Safe (canvas f)) :
    gauge (canvas f)=45 ∧ (f.filter (fun s => !(upright s))).length%2=1 := by
  have s : span (canvas f)=6 := by simp [span,canvas,h]
  have := (tied (valid_chart _) w).2 0 (by simp [IsGroup])
  have := (tied (valid_chart _) w).2 3 (by simp [IsGroup])
  have := (tied (valid_chart _) w).2 15 (by simp [IsGroup])
  have := once_each h w 6 (by simp [IsPath])
  have := once_each h w 27 (by simp [IsPath])
  have := once_each h w 13 (by simp [IsPath])
  have q : gauge (canvas f)=45 := by unfold gauge;omega
  have m := parity f
  rw [q] at m
  exact ⟨q,by omega⟩

theorem no_reflection (h : rightHanded f) (w : Safe (canvas f)) : f.length≠6 := by
  intro a
  have y := (odd_six a w).2
  have r : (f.filter (fun s => !(upright s)))=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro s m
    obtain ⟨p,b⟩ := List.mem_filter.mp m
    simp [h s p] at b
  rw [r] at y
  contradiction

theorem least_cycle (a : L≠[]) (v : Valid L) (w : Safe L) : 6≤L.length := by
  have := multiple v w
  have z : L.length≠0 := fun b => a (List.eq_nil_of_length_eq_zero b)
  omega

theorem least_orientations :
    (mirrorSix.length=6 ∧ Safe (canvas mirrorSix)) ∧
    (∀ f,f≠[] → Safe (canvas f) → 6≤f.length) ∧
    (halfTurn.length=12 ∧ rightHanded halfTurn ∧ Safe (canvas halfTurn)) ∧
    (∀ f,f≠[] → rightHanded f → Safe (canvas f) → 12≤f.length) := by
  refine ⟨⟨rfl,minimax.2.1.2⟩,?_,⟨twelve_ok.1,twelve_ok.2,minimax.2.2.1.2⟩,?_⟩
  · intro f a w
    have t := multiple (valid_chart f) w
    rw [canvas,List.length_map] at t
    have z : f.length≠0 := fun b => a (List.eq_nil_of_length_eq_zero b)
    omega
  intro f a u w
  have t := multiple (valid_chart f) w
  rw [canvas,List.length_map] at t
  have := no_reflection u w
  have z : f.length≠0 := fun b => a (List.eq_nil_of_length_eq_zero b)
  omega

end Xinghan.Marked.Listen.Hear.Census.Turn
