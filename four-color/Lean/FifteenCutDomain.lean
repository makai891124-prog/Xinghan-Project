import FifteenWheelPhysical
import FifteenCapacity

/-!
每段历史在传入值上的作用是整数平移，但只能在实际走得通的起点上使用。拼接时须传递这个定义域。
-/
namespace Xinghan.Marked.Cut

open Wheel
abbrev Strip := Wheel.Word

def shift (w : Strip) : Int := ((w.map Prod.fst).sum : Int)+(w.map Prod.snd).sum-w.length

theorem shift_join (u v : Strip) : shift (u++v)=shift u+shift v := by
  simp [shift];omega

theorem displacement {w : Strip} {i j : Nat} (h : flow w i=some j) :
    (i:Int)+shift w=j := by
  have e := Wheel.charge h
  unfold shift
  omega

theorem within {w : Strip} {i j : Nat} (a : i≤2) (h : flow w i=some j) : j≤2 := by
  induction w generalizing i with
  | nil => simp [flow] at h;omega
  | cons b w ih =>
    obtain ⟨d,r⟩ := b
    rw [flow] at h
    cases k : advance r (d+i) with
    | none => simp [k] at h
    | some v =>
      obtain ⟨u,f,c⟩ := (rule _ _ _).mp k
      exact ih c.2.1 (by simpa [k] using h)

theorem flow_join (u v : Strip) (i : Nat) : flow (u++v) i=(flow u i).bind (flow v) := by
  induction u generalizing i with
  | nil => rfl
  | cons l u ih =>
    obtain ⟨d,r⟩ := l
    rw [List.cons_append,flow,flow]
    cases advance r (d+i) with
    | none => rfl
    | some t => exact ih t

def same (u v : Strip) := ∀ i, i≤2 → flow u i=flow v i

theorem congruent {u v : Strip} (h : same u v) (l r : Strip) :
    same (l++u++r) (l++v++r) := by
  intro i a
  rw [flow_join,flow_join,flow_join,flow_join]
  cases z : flow l i with
  | none => rfl
  | some j => simp [h j (within a z)]

theorem gives_same {u v : Strip} (h : same u v) : fixed u=fixed v := by
  simp only [fixed,back,h 0 (by decide),h 1 (by decide),h 2 (by decide)]

def alive (w : Strip) (i : Nat) := (flow w i).isSome.toNat

theorem bound (w : Strip) (i : Nat) : alive w i≤1 := by
  unfold alive;cases (flow w i).isSome <;> decide

theorem moves (w : Strip) {i : Nat} (a : i≤2) : alive w i=0 ∨
    (0≤(i:Int)+shift w ∧ (i:Int)+shift w≤2) := by
  unfold alive
  cases h : flow w i with
  | none => exact Or.inl rfl
  | some j => right;rw [displacement h];have t := within a h;omega

theorem by_domain {u v : Strip} {i} (d : alive u i=alive v i)
    (k : alive u i≠0 → shift u=shift v) : flow u i=flow v i := by
  cases a : flow u i <;> cases b : flow v i <;> simp [alive,a,b] at d k ⊢
  have p := displacement a
  have q := displacement b
  omega

def dom (w : Strip) := alive w 0+2*alive w 1+4*alive w 2

theorem dom_bound (w : Strip) : dom w<8 := by
  have a := bound w 0
  have b := bound w 1
  have c := bound w 2
  unfold dom;omega

end Xinghan.Marked.Cut
