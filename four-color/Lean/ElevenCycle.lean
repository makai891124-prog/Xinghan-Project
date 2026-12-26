import TenDivide

/-!
# 有限状态上的有向回路

每份状态都至少有一个后继时，沿关系走得足够远必有重复。
截出闭走后按单位权删去重复顶点，不要求选中的后继唯一。
-/

namespace Xinghan.Joint

open Classical

variable {S : Type}

theorem line_units (es : List (S × S)) :
    lineSum (fun _ _ => 1) es = (es.length : Int) := by
  induction es with
  | nil => rfl
  | cons e l ih => rw [line_cons,List.length_cons,ih]; omega

theorem finite_travel_cycle (xs : List S) (R : S → S → Prop)
    (ne : xs ≠ []) (step : ∀ a ∈ xs, ∃ b ∈ xs, R a b) :
    ∃ a ∈ xs, ∃ es, Travel R a a es ∧ (es.map Prod.fst).Nodup ∧
      0 < es.length ∧ ∀ p ∈ es, p.1 ∈ xs := by
  let T := fun a b => R a b ∧ a ∈ xs
  have grow (n : Nat) (a : S) (m : a ∈ xs) :
      ∃ b es, Travel T a b es ∧ es.length = n := by
    induction n generalizing a with
    | zero => exact ⟨a,[],.here _,rfl⟩
    | succ n ih =>
      obtain ⟨b,h,e⟩ := step a m
      obtain ⟨d,l,t,len⟩ := ih b h
      exact ⟨d,_,.next ⟨e,m⟩ t,by simp [len]⟩
  obtain ⟨a,m⟩ := List.exists_mem_of_ne_nil xs ne
  obtain ⟨b,es,t,len⟩ := grow (xs.length+1) a m
  have subset {u v l} (path : Travel T u v l) : l.map Prod.fst ⊆ xs :=
    fun {_} h => path.starts (Q := fun x => x ∈ xs) (fun _ _ e => e.2) _ h
  have repeat' : ¬ (es.map Prod.fst).Nodup := by
    intro nd
    have bound := nd.length_le_of_subset (subset t)
    rw [List.length_map] at bound
    omega
  obtain ⟨_,_,q,_,_,_,k,_,pos,_⟩ := t.split_repeat repeat'
  have weight : 0 < lineSum (fun _ _ => 1) q := by rw [line_units]; omega
  obtain ⟨u,l,h,nd,w⟩ := k.positive_simple weight
  rw [line_units] at w
  have first : u ∈ l.map Prod.fst := by
    cases h with
    | here => simp at w
    | next => simp
  exact ⟨u,subset h first,l,h.enlarge (fun _ _ e => e.1),nd,by omega,
    fun p mp => subset h (List.mem_map_of_mem mp)⟩

theorem finite_travel_four (xs : List S) (R : S → S → Prop)
    (ne : xs ≠ []) (step : ∀ a ∈ xs, ∃ b ∈ xs, R a b)
    (one : ∀ a ∈ xs, ¬ R a a)
    (two : ∀ a ∈ xs, ∀ b ∈ xs, R a b → ¬ R b a)
    (three : ∀ a ∈ xs, ∀ b ∈ xs, ∀ c ∈ xs, R a b → R b c → ¬ R c a) :
    ∃ a ∈ xs, ∃ es, Travel R a a es ∧ (es.map Prod.fst).Nodup ∧
      4 ≤ es.length ∧ ∀ p ∈ es, p.1 ∈ xs := by
  obtain ⟨a,m,es,t,nd,h,mem⟩ := finite_travel_cycle xs R ne step
  refine ⟨a,m,es,t,nd,?_,mem⟩
  cases t with
  | here => contradiction
  | @next _ b _ q e t =>
    cases t with
    | here => exact (one _ m e).elim
    | @next _ c _ r f t =>
      have mb := mem (b,c) (by simp)
      cases t with
      | here => exact (two _ m _ mb e f).elim
      | @next _ d _ p g t =>
        have mc := mem (c,d) (by simp)
        cases t with
        | here => exact (three _ m _ mb _ mc e f g).elim
        | next => simp

end Xinghan.Joint
