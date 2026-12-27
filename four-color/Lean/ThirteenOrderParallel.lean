import ThirteenOrderAlign

/-! 两套配对在相同点列上同步读取，端点、长度与出现位置均保留。 -/

namespace Xinghan.Joint.Ordered

open Xinghan.Joint.Crossing

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Euler (degreeSum neighbors)
open Xinghan.Flux (Integrates)

variable {V : Type} {G H : Graph V} {x y a b c d e z w u v : V} {s l : List V}
  {A B K : V → Prop} {h : V → Bool} {W : V → V → Int}

variable {F L R : Bool → V → Prop} {i : Bool}

variable {T U : V → V → Prop}

theorem Parallel.length (g : Parallel T l s) : l.length = s.length := by
  induction g with
  | nil => rfl
  | cons _ _ h => simp [h]

theorem Parallel.map (g : Parallel T l s) (f : ∀ a b, T a b → U a b) :
    Parallel U l s := by
  induction g with
  | nil => exact .nil
  | cons t _ ih => exact .cons (f _ _ t) ih

theorem Parallel.zip (g : Parallel T l s) (f : Parallel U l s) :
    Parallel (fun i j => T i j ∧ U i j) l s := by
  induction g with
  | nil => exact .nil
  | cons t _ ih =>
    cases f with
    | cons q _ => exact .cons ⟨t,q⟩ (ih ‹_›)

theorem Parallel.pos (g : Parallel T l s) (n : Nat) (h : n < l.length)
    (k : n < s.length) : T l[n] s[n] := by
  induction g generalizing n with
  | nil => simp at h
  | cons t _ ih =>
    cases n with
    | zero => exact t
    | succ n =>
      simp only [List.length_cons,Nat.succ_lt_succ_iff] at h k
      exact ih n h k

theorem Parallel.has (g : Parallel T l s) (m : a ∈ l) : ∃ b ∈ s, T a b := by
  induction g with
  | nil => cases m
  | cons t _ ih =>
    rcases List.mem_cons.mp m with rfl|h
    · exact ⟨_,by simp,t⟩
    obtain ⟨b,q,e⟩ := ih h
    exact ⟨b,List.mem_cons_of_mem _ q,e⟩

theorem Bands.synchronize {U : Bool → V → Prop} (m : Bands G x y F L R)
    (n : Bands G x y U L R) (f : Strip G L i a l z) (g : Strip G R i a s z) :
    Parallel (fun j k => ∃ t, L t j ∧ R t k ∧
      Walk G.edge (F t) j k ∧ Walk G.edge (U t) j k) (a :: l) (a :: s) := by
  apply ((m.align_shared f g).zip (n.align_shared f g)).map
  rintro j k ⟨⟨t,h,d,p⟩,r,w,_,q⟩
  have eq : r = t := by
    apply Classical.byContradiction
    intro no
    rw [Bool.eq_not_of_ne no] at w
    exact m.split _ _ (m.inside h) (m.inside w)
  subst r
  exact ⟨t,h,d,p,q⟩

end Xinghan.Joint.Ordered
