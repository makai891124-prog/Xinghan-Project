import FifteenPrice

/-!
一份最低价证书同时产生多条原图上的偶子图。价格互异时，
有点的每个圆盘各贡献一条，任意非空子族的对称差仍有边。
-/

namespace Xinghan.Marked
open Q

variable {S E : Type} {s : List S} {ls : List (List S)} {d : S → Nat}

def lit (s : List S) (d : S → Nat) := s.filter fun i => decide (0 < d i)

theorem mem_lit {i : S} : i ∈ lit s d ↔ i ∈ s ∧ 0 < d i := by simp [lit]

theorem lit_bound (s : List S) (d : S → Nat) (h : ∀ i ∈ s, d i ≤ 2) :
    timesUsed s d ≤ 2*(lit s d).length := by
  induction s with
  | nil => simp [timesUsed]
  | cons x s ih =>
    have a := h x List.mem_cons_self
    have b := ih (fun i m => h _ (List.mem_cons_of_mem _ m))
    unfold lit at *
    by_cases e : 0 < d x <;> simp [timesUsed,e] <;> omega

variable [DecidableEq S]

theorem live_dot_bound (h : LiveFilm s ls d) : ∀ i ∈ s, d i ≤ 2 := by
  induction ls generalizing d with
  | nil =>
    obtain ⟨_,_,g,v⟩ := h
    have le : timesUsed s d ≤ 2*s.length := by simpa [degreeZero] using Nat.le_of_eq g
    rw [doubled,show gates ([] : List (List S)) = fun _ => 1 from rfl,read_one,cup_last _ _ le] at v
    split at v
    next e =>
      intro i m
      exact Nat.le_of_eq (of_decide_eq_true (List.all_eq_true.mp e i m))
    exact False.elim (one_nz v.symm)
  | cons a ls ih =>
    obtain ⟨i,_,t⟩ := resupply h
    intro j k
    have f := ih t j k
    unfold raiseAt at f
    split at f <;> omega

theorem lit_lower (h : LiveFilm s ls d) : 2*s.length ≤ 2*(lit s d).length + ls.length := by
  have e := lit_bound s d (live_dot_bound h)
  have a := h.2.2.1
  unfold degreeZero at a
  omega

def drawOne (i : S) (d : S → Nat) := fun j => if j = i then d j - 1 else d j

theorem refund {i : S} (m : 0 < d i) : raiseAt i (drawOne i d) = d := by
  funext j
  by_cases e : j = i <;> simp [raiseAt,drawOne,e] <;> omega

def traceMask (s : List S) (ls : List (List S)) (d : S → Nat)
    (label : E → List S) (i : S) := pulseMask s ls (drawOne i d) label

theorem trace_on {label : E → List S} {i : S} {e : E} (m : i ∈ lit s d)
    (f : LiveFilm s ls d) (view : label e = [i]) : traceMask s ls d label i e = true := by
  obtain ⟨t,u⟩ := mem_lit.mp m
  rw [traceMask,pulseMask,view,pulse_dot f.1 ls _ t,refund u,f.2.2.2]
  rfl

theorem trace_off {w : S → Nat} {label : E → List S} {i j : S} {e : E}
    (h : MinBill w s ls d) (m : i ∈ lit s d) (y : j ∈ s) (less : w j < w i)
    (view : label e = [j]) : traceMask s ls d label i e = false := by
  obtain ⟨t,u⟩ := mem_lit.mp m
  have p : MinBill w s ls (raiseAt i (drawOne i d)) := by rwa [refund u]
  rw [traceMask,pulseMask,view,cheap_off p t y less]
  rfl

omit [DecidableEq S] in
theorem fold_dark (g : S → Bool) (a : List S) (h : ∀ i ∈ a, g i = false) : foldX g a = false := by
  induction a with
  | nil => rfl
  | cons x s ih =>
    rw [foldX,h x List.mem_cons_self,ih (fun i m => h i (List.mem_cons_of_mem _ m))]
    rfl

def Visible (fs : List (Star E)) (label : E → List S) (s : List S) :=
  ∀ j ∈ s, ∃ e ∈ edges fs, label e = [j]

def IndependentMasks (fs : List (Star E)) (b : List S) (f : S → E → Bool) :=
  ∀ a : List S, a ≠ [] → a.Nodup → (∀ i ∈ a, i ∈ b) →
    ∃ e ∈ edges fs, foldX (fun i => f i e) a = true

theorem trace_independent {w : S → Nat} {fs : List (Star E)} {label : E → List S}
    (o : ∀ i ∈ s, ∀ j ∈ s, w i = w j → i = j) (h : MinBill w s ls d)
    (v : Visible fs label s) : IndependentMasks fs (lit s d) (traceMask s ls d label) := by
  intro a ne nd sub
  have nm : a.map w ≠ [] := fun r => ne (List.map_eq_nil_iff.mp r)
  obtain ⟨j,m,low⟩ := List.mem_map.mp (List.min_mem nm)
  have t := (mem_lit.mp (sub j m)).1
  obtain ⟨e,b,f⟩ := v j t
  refine ⟨e,b,?_⟩
  rw [fold_perm _ (List.perm_cons_erase m),foldX,trace_on (sub j m) h.1 f]
  have dark : ∀ i ∈ a.erase j, traceMask s ls d label i e = false := by
    intro i p
    have q := List.mem_of_mem_erase p
    have r := sub i q
    have l : w j ≤ w i := by rw [low]; exact List.min_le_of_mem (List.mem_map.mpr ⟨i,q,rfl⟩)
    have u : w j ≠ w i := by
      intro k
      have y := o j t i (mem_lit.mp r).1 k
      subst i
      exact nd.not_mem_erase p
    exact trace_off h r t (by omega) f
  rw [fold_dark _ _ dark]
  rfl

def positionCost (s : List S) (i : S) := s.idxOf i

theorem position_inj (s : List S) : ∀ i ∈ s, ∀ j ∈ s, positionCost s i = positionCost s j → i = j := by
  intro i h j k e
  have a := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr h)
  have b := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr k)
  unfold positionCost at e
  rw [← a,← b]
  congr 1

theorem cycle_family {fs : List (Star E)} {label : E → List S}
    (live : LiveFilm s ls d) (v : Visible fs label s) (k : fits fs label ls = true) :
    ∃ t, LiveFilm s ls t ∧ (lit s t).Nodup ∧
      2*s.length ≤ 2*(lit s t).length + ls.length ∧
      (∀ i ∈ lit s t, EvenAt fs (traceMask s ls t label i)) ∧
      IndependentMasks fs (lit s t) (traceMask s ls t label) := by
  obtain ⟨t,h⟩ := min_bill_exists (positionCost s) live
  exact ⟨t,h.1,List.filter_sublist.nodup h.1.1,lit_lower h.1,
    fun _ _ => pulse_even k s _,trace_independent (position_inj s) h v⟩

end Xinghan.Marked
