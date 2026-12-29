import FifteenRise

/-!
从实边号到标记因子。把每一次放点单独乘上这条实边的线性式，再交给已有的换向求和证明。
-/
namespace Xinghan.Marked.AtEdge
open Q
variable {S E : Type}

def live (g : List (Star E)) (q : List E) :=
  ∀ e ∈ q, ∃ v ∈ g, e=v.1 ∨ e=v.2.1 ∨ e=v.2.2

def marked (label : E → List S) (q : List E) (r : List (List S)) :=
  r ++ q.map label

theorem marked_value (label : E → List S) (q : List E) (r : List (List S))
    (c : S → P) :
    gates (marked label q r) c = gates r c * gates (q.map label) c := by
  unfold marked
  induction r with
  | nil => simp [gates]
  | cons _ _ ih => simp only [List.cons_append,gates,ih,massoc]

theorem none (s : List S) : timesUsed s (fun _ => 0)=0 := by
  induction s <;> simp_all [timesUsed]

variable [DecidableEq S]

def value (label : E → List S) (q : List E) (r : List (List S)) (s : List S) :=
  read s (fun c => gates r c * gates (q.map label) c) (cupShift (fun _ => 0))

theorem as_gate (label : E → List S) (q : List E) (r : List (List S)) (s : List S) :
    value label q r s = doubled s (marked label q r) (fun _ => 0) := by
  have h : gates (marked label q r)=fun c => gates r c * gates (q.map label) c :=
    funext (marked_value _ _ _)
  rw [value,doubled,h]

theorem sound {g : List (Star E)} {label : E → List S} {q : List E}
    {r vs : List (List S)} {s : List S}
    (l : live g q) (h : s.Nodup) (w : used s (marked label q r))
    (p : fits g label (marked label q r)=true)
    (d : directions s vs (bundle s (fun _ => 0) (marked label q r))=true) :
    live g q ∧ q.length+r.length=2*s.length ∧ value label q r s=1 ∧
      Proper g (recoverColor label s (fun _ => 0) vs (marked label q r)) := by
  obtain ⟨u,v⟩ := mixed_sound h d
  rw [degreeZero,none,marked,List.length_append,List.length_map] at u
  exact ⟨l,by omega,(as_gate _ _ _ _).trans v,recover_ok p w d⟩

end Xinghan.Marked.AtEdge
