import FifteenExchangeDeflate

/-!
从表中找一对真读数，记下两行，再按交换等式扣掉已经能预知的部分。
-/
namespace Xinghan.Marked.Exchange

variable {S : Type}
variable {s : List S} {a b i j : S} {w g : S → S → Bool}
variable {u v z : S → Bool}

def focus (s : List S) (w : S → S → Bool) :=
  (s.flatMap fun x => s.map fun y => (x,y)).find? fun r => w r.1 r.2

theorem found (j : focus s w = some (a,b)) : a ∈ s ∧ b ∈ s ∧ w a b = true := by
  have r := List.find?_some j
  have m := List.mem_of_find?_eq_some j
  simp only [List.mem_flatMap,List.mem_map,Prod.mk.injEq] at m
  obtain ⟨x,i,y,k,rfl,rfl⟩ := m
  exact ⟨i,k,r⟩

theorem dark (j : focus s w = none) (m : a ∈ s) (n : b ∈ s) : w a b = false := by
  have k := List.find?_eq_none.mp j (a,b)
  exact Bool.eq_false_iff.mpr
    (k (List.mem_flatMap.mpr ⟨a,m,List.mem_map.mpr ⟨b,n,rfl⟩⟩))

variable [DecidableEq S]
def rest (s : List S) (a b : S) := (s.erase a).erase b

theorem cut_size (m : a ∈ s) (n : b ∈ s) (e : a ≠ b) :
    (rest s a b).length + 2 = s.length := by
  have p := List.length_erase_of_mem m
  have r := List.length_erase_of_mem ((List.mem_erase_of_ne (Ne.symm e)).mpr n)
  have i : 0 < s.length := List.length_pos_of_mem m
  have j : 0 < (s.erase a).length := List.length_pos_of_mem ((List.mem_erase_of_ne (Ne.symm e)).mpr n)
  unfold rest
  omega

def build : Nat → List S → (S → S → Bool) → List (Layer S)
  | 0,_,_ => []
  | n+1,s,w =>
    match focus s w with
    | none => []
    | some (a,b) => (w a,w b)::build n (rest s a b) (clear w a b)

theorem stays_off (h : Alt w) (k : ∀ j, w i j = false)
    (n : Nat) (s : List S) (j : S) : sum (build n s w) i j = false := by
  induction n generalizing w s with
  | zero => rfl
  | succ n ih =>
    rw [build]
    cases focus s w with
    | none => rfl
    | some p =>
      obtain ⟨a,b⟩ := p
      have r (t : S) : clear w a b i t = false := by
        simp [clear,pair,h.symm a i,h.symm b i,k]
      change (pair _ _ _ _ ^^ sum _ _ _) = _
      rw [ih (h.clear_pair a b) r]
      simp [pair,h.symm a i,h.symm b i,k]


theorem restore {n : Nat} (h : Alt w) (k : w a b = true)
    (r : Realizes (rest s a b) (clear w a b) (build n (rest s a b) (clear w a b))) :
    Realizes s (clear w a b) (build n (rest s a b) (clear w a b)) := by
  intro i m j p
  have f := h.clear_pair a b
  by_cases e : i=a
  · subst i
    rw [left_off h k,stays_off f (left_off h k)]
  by_cases g : i=b
  · subst i
    rw [right_off h k,stays_off f (right_off h k)]
  by_cases y : j=a
  · subst j
    rw [f.symm,sum_symm,left_off h k,stays_off f (left_off h k)]
  by_cases z : j=b
  · subst j
    rw [f.symm,sum_symm,right_off h k,stays_off f (right_off h k)]
  exact r i ((List.mem_erase_of_ne g).mpr ((List.mem_erase_of_ne e).mpr m))
    j ((List.mem_erase_of_ne z).mpr ((List.mem_erase_of_ne y).mpr p))

theorem build_ok {n : Nat} (h : Alt w) (q : s.length ≤ n) :
    Realizes s w (build n s w) ∧ 2*(build n s w).length ≤ s.length := by
  induction n generalizing s w with
  | zero =>
    have k := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero q)
    subst s
    exact ⟨fun _ m => by contradiction,Nat.le_refl _⟩
  | succ n ih =>
    rw [build]
    cases j : focus s w with
    | none => exact ⟨fun _ i _ k => dark j i k,Nat.zero_le _⟩
    | some p =>
      obtain ⟨a,b⟩ := p
      obtain ⟨m,t,k⟩ := found j
      have ne : a ≠ b := by intro e; subst b; rw [h.diag] at k; contradiction
      have le := cut_size m t ne
      obtain ⟨v,c⟩ := ih (s := rest s a b) (h.clear_pair a b) (by omega)
      change Realizes _ _ ((_,_)::_) ∧ _
      constructor
      · intro i r j u
        rw [sum,← restore h k v i r j u,clear]
        simp [Bool.xor_left_comm]
      change 2*((w a,w b)::build n (rest s a b) (clear w a b)).length ≤ s.length
      rw [List.length_cons]
      omega

end Xinghan.Marked.Exchange
