import FifteenExchangeRead

/-!
四个位置的交换恒等式。先展开再把重复项配对，不枚举图。
-/
namespace Xinghan.Marked.Exchange

open Q Pivot Wide

variable {S : Type} [DecidableEq S]
variable {a b c d x y : S} {l k s t : List S} {ls gs : List (List S)}

theorem xcancel (a b : Bool) : (a ^^ (a ^^ b)) = b := by
  rw [← Bool.xor_assoc,Bool.xor_self,Bool.false_xor]

omit [DecidableEq S] in
theorem identity (u v : S → Bool) (a b c d : S) :
    (pair u v a b && pair u v c d) =
    ((pair u v a c && pair u v b d) ^^ (pair u v a d && pair u v b c)) := by
  simp only [pair,Bool.and_xor_distrib_left,Bool.and_xor_distrib_right]
  simp only [Bool.and_left_comm,Bool.and_comm,Bool.xor_assoc,Bool.xor_left_comm,
    Bool.xor_comm,xcancel,Bool.xor_self,Bool.false_xor]


variable {w f : S → S → Bool}

def readPair (w : S → S → Bool) (a b : S) : Bool :=
  if a=b then false else w a b

omit [DecidableEq S] in
theorem pair_diag (u v : S → Bool) (a : S) : pair u v a a = false := Bool.xor_self _

omit [DecidableEq S] in
theorem pair_symm (u v : S → Bool) (a b : S) : pair u v a b = pair u v b a :=
  Bool.xor_comm _ _

theorem measured (p : TwoRows s w) :
    ∃ u v, ∀ i ∈ s, ∀ j ∈ s, readPair w i j = pair u v i j := by
  obtain ⟨u,v,z⟩ := p
  refine ⟨u,v,fun i m j n => ?_⟩
  rw [readPair]
  split
  next e => subst j; rw [pair_diag]
  next e => exact z i m j n e

def predict (w : S → S → Bool) (a b i j : S) :=
  pair (readPair w a) (readPair w b) i j

theorem local_law (p : TwoRows s w) (ia : a ∈ s) (ib : b ∈ s)
    (ix : x ∈ s) (iy : y ∈ s) :
    (readPair w a b && readPair w x y) = predict w a b x y := by
  obtain ⟨u,v,z⟩ := measured p
  rw [predict,pair,z a ia b ib,z x ix y iy,z a ia x ix,z b ib y iy,z a ia y iy,z b ib x ix]
  simpa only [Bool.and_comm] using identity u v a b x y

theorem forecast (p : TwoRows s w) (ia : a ∈ s) (ib : b ∈ s)
    (key : readPair w a b = true) (ix : x ∈ s) (iy : y ∈ s) :
    readPair w x y = predict w a b x y := by
  simpa only [key,Bool.true_and] using local_law p ia ib ix iy

theorem boundary_iff (ia : a ∈ s) (ib : b ∈ s) (key : readPair w a b = true) :
    TwoRows s w ↔ ∀ i ∈ s, ∀ j ∈ s, readPair w i j = predict w a b i j := by
  refine ⟨fun p _ ix _ iy => forecast p ia ib key ix iy,fun q => ?_⟩
  refine ⟨readPair w a,readPair w b,fun i ix j iy e => ?_⟩
  simpa only [readPair,e,↓reduceIte] using
    (show readPair w i j = pair (readPair w a) (readPair w b) i j from q i ix j iy)

theorem no_chain {le : S → S → Bool} {ms : List (Move S)}
    (e : ls.length = 2*(ms.map disk).length + 2)
    (n : ¬TwoRows s (light (ms.map disk) s ls)) :
    contract le s ms ls = none := by
  cases h : contract le s ms ls with
  | none => rfl
  | some r => exact (n (two_of_exact (contract_exact h) e)).elim


theorem coeff_order (h : s.Perm t) (ls : List (List S)) (d : S → Nat) :
    coefficient s ls d = coefficient t ls d := by
  induction ls generalizing d with
  | nil =>
    have v : (∀ i ∈ s, d i = 2) ↔ ∀ i ∈ t, d i = 2 :=
      ⟨fun a _ b => a _ (h.symm.subset b),fun a _ b => a _ (h.subset b)⟩
    simp only [coefficient,List.all_eq_true,decide_eq_true_eq,v]
  | cons l r ih =>
    rw [coefficient,coefficient]
    exact aggregate_ext _ _ _ _ (fun _ _ => ih _)

theorem light_order {u v : List S} (ht : u.Perm t) (hs : v.Perm s) (ls : List (List S)) :
    light u v ls = light t s ls := by
  have m : mark v = mark s := by
    funext i j k
    simp only [mark,hs.mem_iff]
  funext i j
  rw [light,light,m,coeff_order (ht.append hs)]

omit [DecidableEq S] in
theorem transfer_rows (h : t.Perm s) (k : TwoRows t w) : TwoRows s w := by
  obtain ⟨u,v,r⟩ := k
  exact ⟨u,v,fun _ i _ j => r _ (h.symm.subset i) _ (h.symm.subset j)⟩

theorem excluded {le : S → S → Bool} {ms : List (Move S)} {v : List S}
    (t' : (ms.map disk).Perm t) (s' : v.Perm s)
    (e : ls.length = 2*t.length + 2) (n : ¬TwoRows s (light t s ls)) :
    contract le v ms ls = none := by
  apply no_chain (by rw [t'.length_eq,e])
  intro p
  rw [light_order t' s'] at p
  exact n (transfer_rows s' p)

end Xinghan.Marked.Exchange
