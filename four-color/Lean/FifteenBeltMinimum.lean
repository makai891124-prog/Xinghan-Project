import FifteenNeighbors
import FifteenBeltJoin

/-!
把两端奇偶和同面区分都写在同一张带状网上。
给定 n 次加圈，任意这样的表都至少四位。给出来自四次放点的表。
-/

namespace Xinghan.Marked.Belt
open Place

structure Book (n b : Nat) (w : Place → Place → Nat) : Prop where
  width : ∀ x y, meets n x y → w x y < 2^b
  same : ∀ x y, meets n x y → w x y = w y x
  even : ∀ x y z, (x,y,z) ∈ grid n → w x y ^^^ w y z = w z x
  localNe : ∀ z x y, meets n z x → meets n z y → x ≠ y → w z x ≠ w z y

def nook (t i : Nat) : Place :=
  if i < 4 then ring (t+1) ⟨i%4,Nat.mod_lt _ (by decide)⟩
  else if i < 8 then ring t ⟨i%4,Nat.mod_lt _ (by decide)⟩ else north

theorem at_top (t : Nat) (i : Sector) : nook t i.val = ring (t+1) i := by
  rw [nook,ite_eq_left i.isLt]
  have h : (⟨i.val%4,Nat.mod_lt _ (by decide)⟩ : Sector) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rw [h]

theorem at_next (t : Nat) (i : Sector) : nook t (4+i.val) = ring t i := by
  rw [nook,ite_eq_right (by omega),ite_eq_left (by omega)]
  have h : (⟨(4+i.val)%4,Nat.mod_lt _ (by decide)⟩ : Sector) = i := Fin.ext (by change (4+i.val)%4 = i.val; omega)
  rw [h]

theorem on_patch {i j : Nat} (t : Nat) (m : around i j) :
    meets (t+1) (nook t i) (nook t j) := by
  have symm (p q : Nat) (d : (i,j) ∈ side p q) (h : meets (t+1) (nook t p) (nook t q)) :
      meets (t+1) (nook t i) (nook t j) := by
    simp only [side,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at d
    rcases d with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h
    exact h.symm
  obtain ⟨a,b,d⟩ := List.mem_flatMap.mp m
  let p : Sector := ⟨a,List.mem_range.mp b⟩
  let q := clockwise p
  simp only [List.mem_append] at d
  rcases d with (((r|r)|r)|r)|r
  · apply symm _ _ r
    erw [at_top t p]; exact .inr (.top _)
  · apply symm _ _ r
    erw [at_top t p,at_top t q]; exact .inl (.along (Nat.le_refl _) _)
  · apply symm _ _ r
    erw [at_top t p,at_next t p]; exact .inr (.step (Nat.le_refl _) (.inl rfl))
  · apply symm _ _ r
    erw [at_top t q,at_next t p]; exact .inr (.step (Nat.le_refl _) (.inr rfl))
  apply symm _ _ r
  erw [at_next t p,at_next t q]; exact .inl (.along (Nat.le_succ _) _)

theorem nook_sep (t : Nat) {i j z : Nat} (a : around z i) (d : around z j) (e : i ≠ j) :
    nook t i ≠ nook t j := by
  have v : ∀ r ∈ patch, r.2 < 9 := by decide
  have u := v (z,i) a
  have w := v (z,j) d
  change i < 9 at u
  change j < 9 at w
  intro h
  simp only [nook] at h
  split at h <;> split at h <;> try split at h
  all_goals try split at h
  all_goals simp only [Place.ring.injEq,Fin.mk.injEq,reduceCtorEq] at h <;> omega

theorem wedge (t : Nat) (p : Sector) :
    (north,ring (t+1) p,ring (t+1) (clockwise p)) ∈ grid (t+1) ∧
    (ring (t+1) (clockwise p),ring (t+1) p,ring t p) ∈ grid (t+1) ∧
    (ring t p,ring t (clockwise p),ring (t+1) (clockwise p)) ∈ grid (t+1) := by
  have m : ∀ j : Sector, j ∈ sectors := by decide
  have lemma1 : ∀ l ∈ strip t p, l ∈ grid (t+1) :=
    fun _ u => List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨t,List.mem_range.mpr (Nat.lt_succ_self _),List.mem_flatMap.mpr ⟨p,m _,u⟩⟩)
  exact ⟨List.mem_append_left _ (List.mem_flatMap.mpr ⟨p,m _,List.mem_cons_self⟩),
    lemma1 _ List.mem_cons_self, lemma1 _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩

theorem book_min {t b : Nat} {w : Place → Place → Nat} (h : Book (t+1) b w) : 4 ≤ b := by
  apply four_required (w:=fun i j => w (nook t i) (nook t j))
  · refine ⟨fun _ _ u => h.width _ _ (on_patch _ u),fun _ _ u => h.same _ _ (on_patch _ u),?_,?_,?_⟩
    · intro i m
      let p : Sector := ⟨i,m⟩
      erw [at_top t p,at_top t (clockwise p)]
      have e := h.even _ _ _ (wedge t p).1
      rw [h.same _ _ (.inl (.top _))] at e
      rw [show nook t 8 = north from rfl,← e,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
    · intro i m
      let p : Sector := ⟨i,m⟩
      erw [at_top t p,at_top t (clockwise p),at_next t p]
      have e := h.even _ _ _ (wedge t p).2.1
      rw [h.same _ _ (.inr (.along (Nat.le_refl _) p)),
          h.same _ _ (.inl (.step (Nat.le_refl _) (.inr rfl)))] at e
      exact e.symm
    intro i m
    let p : Sector := ⟨i,m⟩
    erw [at_top t (clockwise p),at_next t p,at_next t (clockwise p)]
    have e := h.even _ _ _ (wedge t p).2.2
    rw [h.same _ _ (.inl (.step (Nat.le_refl _) (.inl rfl)))] at e
    rw [← e,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
  exact fun _ _ _ a d e => h.localNe _ _ _ (on_patch _ a) (on_patch _ d) (nook_sep _ a d e)

def pack (a b c d : Bool) := a.toNat+2*b.toNat+4*c.toNat+8*d.toNat
def num (f : Sector → Bool) := pack (f 0) (f 1) (f 2) (f 3)
def lampWord (n : Nat) (x y : Place) := num (fun b => ray (phase n 0) b n (pair n b x y))

theorem num_ne {f g : Sector → Bool} (h : num f = num g) : f = g := by
  have t : ∀ a b c d i j k l : Bool,
      pack a b c d = pack i j k l → a = i ∧ b = j ∧ c = k ∧ d = l := by decide
  obtain ⟨a,b,c,d⟩ := t _ _ _ _ _ _ _ _ h
  funext r
  have v : ∀ p : Sector, p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by decide
  rcases v r with rfl|rfl|rfl|rfl <;> assumption

theorem num_bd (f : Sector → Bool) : num f < 2^4 := by
  have h : ∀ a b c d, pack a b c d < 2^4 := by decide
  exact h _ _ _ _

theorem word_diff {n : Nat} {x y : Place} (h : meets n x y) :
    lampWord n x y = num (score n x) ^^^ num (score n y) := by
  have t : ∀ a b c d i j k l : Bool,
      pack (a ^^ i) (b ^^ j) (c ^^ k) (d ^^ l) = pack a b c d ^^^ pack i j k l := by decide
  obtain ⟨u,v,_⟩ := ends h
  have f (b : Sector) : ray (phase n 0) b n (pair n b x y) = (score n x b ^^ score n y b) := by
    rw [← read_chart u,← read_chart v]
    exact hit_add ..
  simp only [lampWord,num,f,t]

theorem four_enough (n : Nat) : Book n 4 (lampWord n) := by
  refine ⟨fun _ _ _ => num_bd _,?_,?_,?_⟩
  · intro x y m
    rw [word_diff m,word_diff (show meets n y x from m.symm),Nat.xor_comm]
  · intro x y z m
    obtain ⟨a,b,c⟩ := grid_edges m
    rw [word_diff a,word_diff b,word_diff c,cancel,Nat.xor_comm]
  intro z x y h k neq d
  obtain ⟨_,a,c⟩ := ends h
  obtain ⟨_,f,g⟩ := ends k
  rw [word_diff h,word_diff k] at d
  have r := congrArg (fun t => num (score n z) ^^^ t) d
  simp only [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor] at r
  apply neq
  unfold close at c g
  exact score_local a f (by omega) (by omega) (num_ne r)

theorem exact_four {n b : Nat} (h : 1 ≤ n) : (∃ w, Book n b w) ↔ 4 ≤ b := by
  constructor
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    exact fun ⟨_,v⟩ => book_min v
  intro d
  have m := four_enough n
  exact ⟨lampWord n, fun i j k => Nat.lt_of_lt_of_le (m.width i j k)
    (Nat.pow_le_pow_right (by decide) d), m.same, m.even, m.localNe⟩

end Xinghan.Marked.Belt
