import CoherentFace

/-!
# 同一冻结切片上的两组互补方形

在四位临界情形，每份起点恰有两位活跃。任意一对的逐点符号积与
互补那一对相同。三个配对的符号积之和为 -1，故某一配对的两组
内积都至多是总点数的负三分之一。对同一张表沿四个不同方向求和，
每组都必须有至少两个背景能承载有向四步回路。背景分属互补坐标，
故任意拼成的一份起点都能同时参与两条回路。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Kempe (Color)
open Xinghan.Twin (K)
open Xinghan.CoherentTrap (Edge fire)
open Xinghan.Flux (Surface)
open Xinghan.SignCube (sum_add)
open Xinghan.ReturnOrder (Frozen set_off set_at)

section

variable {I : Type} {L : List I} {i j k m : I} {F : (I → Bool) → I → Bool}
  {xs : List (I → Bool)} {s t : I → Bool}

noncomputable def signProd (F : (I → Bool) → I → Bool) (i j : I) (s : I → Bool) :=
  spin F s i * spin F s j

noncomputable def faceTotal (i j : I) (g : (I → Bool) → Int) (s : I → Bool) :=
  g s + g (toggleAt i s) + g (toggleAt j s) + g (toggleAt j (toggleAt i s))

def Turns (F : (I → Bool) → I → Bool) (i j : I) (s : I → Bool) :=
  faceTotal i j (signProd F i j) s < 0

theorem unit_spin (F : (I → Bool) → I → Bool) (s : I → Bool) (i : I) :
    spin F s i = 1 ∨ spin F s i = -1 := by unfold spin; split <;> simp

theorem unit_prod (F : (I → Bool) → I → Bool) (s : I → Bool) (i j : I) :
    signProd F i j s = 1 ∨ signProd F i j s = -1 := by
  unfold signProd
  rcases unit_spin F s i with a|a <;> rcases unit_spin F s j with b|b <;>
    rw [a,b] <;> decide

theorem sign_product (h : spin F s i + spin F s j + spin F s k + spin F s m = 0) :
    signProd F i j s = signProd F k m s ∧
    signProd F i j s + signProd F i k s + signProd F i m s = -1 := by
  let a := spin F s i
  let b := spin F s j
  let c := spin F s k
  let d := spin F s m
  have sq (u : I) : spin F s u * spin F s u = 1 := by
    rcases unit_spin F s u with e|e <;> rw [e] <;> decide
  have first : a + b = -(c + d) := by
    change a + b + c + d = 0 at h
    omega
  have square := congrArg (fun e => e * e) first
  change (a + b) * (a + b) = -(c + d) * -(c + d) at square
  rw [Int.neg_mul_neg,Int.add_mul,Int.add_mul,Int.mul_add,Int.mul_add,Int.mul_add,Int.mul_add,
    Int.mul_comm b a,Int.mul_comm d c] at square
  have wa : a * a = 1 := sq i
  have wb : b * b = 1 := sq j
  have wc : c * c = 1 := sq k
  have wd : d * d = 1 := sq m
  refine ⟨show a * b = c * d by omega,?_⟩
  unfold signProd
  rw [← Int.mul_add,← Int.mul_add,show spin F s j + spin F s k + spin F s m = -spin F s i
    from by omega,Int.mul_neg,sq]

theorem pairing_sum (xs : List (I → Bool))
    (h : ∀ s ∈ xs, spin F s i + spin F s j + spin F s k + spin F s m = 0) :
    (xs.map (signProd F i j)).sum + (xs.map (signProd F i k)).sum +
      (xs.map (signProd F i m)).sum = -(xs.length : Int) := by
  induction xs with
  | nil => rfl
  | cons s xs ih =>
    have eq := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    have first := (sign_product (h s List.mem_cons_self)).2
    simp only [List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add,Int.natCast_one]
    omega

def Heavy (xs : List (I → Bool)) (g : (I → Bool) → Int) :=
  3 * (xs.map g).sum ≤ -(xs.length : Int)

theorem shared_signs (four : L.length = 4) (h : ∀ s ∈ xs, (L.map (spin F s)).sum = 0) :
    ∃ i j k m, L.Perm [i,j,k,m] ∧ Heavy xs (signProd F i j) ∧ Heavy xs (signProd F k m) := by
  obtain ⟨i,j,k,m,rfl⟩ : ∃ i j k m, L = [i,j,k,m] := by
    rcases L with _|⟨i,_|⟨j,_|⟨k,_|⟨m,_|t⟩⟩⟩⟩ <;> simp_all
  have base (s) (ms : s ∈ xs) :
      spin F s i + spin F s j + spin F s k + spin F s m = 0 := by
    have eq := h s ms
    simp at eq
    omega
  have pick (b c d : I) (perm : [i,j,k,m].Perm [i,b,c,d])
      (good : Heavy xs (signProd F i b)) :
      Heavy xs (signProd F c d) := by
    have eq : xs.map (signProd F i b) = xs.map (signProd F c d) := by
      apply List.map_congr_left
      intro s ms
      have sum := (Ten.perm_sum (perm.map (spin F s))).symm.trans (h s ms)
      simp at sum
      exact (sign_product (show spin F s i + spin F s b + spin F s c + spin F s d = 0
        from by omega)).1
    unfold Heavy
    rw [← eq]
    exact good
  by_cases hj : Heavy xs (signProd F i j)
  · exact ⟨i,j,k,m,.refl _,hj,pick _ _ _ (.refl _) hj⟩
  have swap : [i,j,k,m].Perm [i,k,j,m] := .cons i (.swap _ _ _)
  by_cases hk : Heavy xs (signProd F i k)
  · exact ⟨i,k,j,m,swap,hk,pick _ _ _ swap hk⟩
  have hm : Heavy xs (signProd F i m) := by
    have sum := pairing_sum xs base
    unfold Heavy at *
    omega
  have sm : [i,j,k,m].Perm [i,m,j,k] :=
    .trans (.cons i (.cons j (.swap _ _ _))) (.cons i (.swap _ _ _))
  exact ⟨i,m,j,k,sm,hm,pick _ _ _ sm hm⟩


theorem face_average (nd : xs.Nodup) (ci : ∀ s ∈ xs, toggleAt i s ∈ xs)
    (cj : ∀ s ∈ xs, toggleAt j s ∈ xs) (g : (I → Bool) → Int) :
    (xs.map (faceTotal i j g)).sum = 4 * (xs.map g).sum := by
  unfold faceTotal
  rw [sum_add,sum_add,sum_add,toggle_sum nd ci g,toggle_sum nd cj g,
    toggle_sum nd ci (fun s => g (toggleAt j s)),toggle_sum nd cj g]
  omega

theorem average_gap (g : (I → Bool) → Int) (xs : List (I → Bool))
    (h : ∀ s ∈ xs, -4 ≤ g s) : -4 * (xs.length : Int) ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons t xs ih =>
    have old := ih (fun s ms => h s (List.mem_cons_of_mem _ ms))
    have here := h t List.mem_cons_self
    simp only [List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add,Int.natCast_one]
    omega

/-- 背景按另一对坐标区分。 -/
def Separate (k m : I) (s t : I → Bool) := s k ≠ t k ∨ s m ≠ t m

theorem two_backgrounds (nd : xs.Nodup) (init : ∃ s, s ∈ xs) (mk : m ≠ k)
    (ci : ∀ s ∈ xs, toggleAt i s ∈ xs) (cj : ∀ s ∈ xs, toggleAt j s ∈ xs)
    (ck : ∀ s ∈ xs, toggleAt k s ∈ xs) (cm : ∀ s ∈ xs, toggleAt m s ∈ xs)
    (heavy : Heavy xs (signProd F i j)) :
    ∃ s ∈ xs, ∃ t ∈ xs, Separate k m s t ∧ Turns F i j s ∧ Turns F i j t := by
  let g := signProd F i j
  let a := faceTotal i j g
  have lower (s) : -4 ≤ a s := by
    have r₁ := unit_prod F s i j
    have r₂ := unit_prod F (toggleAt i s) i j
    have r₃ := unit_prod F (toggleAt j s) i j
    have r₄ := unit_prod F (toggleAt j (toggleAt i s)) i j
    unfold a faceTotal g
    omega
  apply byContradiction
  intro no
  have exclude (s) (ms : s ∈ xs) (t) (mt : t ∈ xs) (ne : Separate k m s t) :
      0 ≤ a s ∨ 0 ≤ a t := by
    by_cases bad : a s < 0
    · exact .inr (Int.le_of_not_gt (fun g => no ⟨s,ms,t,mt,ne,bad,g⟩))
    · exact .inl (Int.le_of_not_gt bad)
  have all (s) (ms : s ∈ xs) : -4 ≤ faceTotal k m a s := by
    have hk := ck _ ms
    have hm := cm _ ms
    have hkm := cm _ hk
    have offk (s : I → Bool) : toggleAt m s k = s k := set_off _ _ (Ne.symm mk)
    have offm (s : I → Bool) : toggleAt k s m = s m := set_off _ _ mk
    have atK (s : I → Bool) : toggleAt k s k = !s k := set_at _ _ _
    have atM (s : I → Bool) : toggleAt m s m = !s m := set_at _ _ _
    have n₁ := exclude _ ms _ hk (.inl (by simp [atK]))
    have n₂ := exclude _ ms _ hm (.inr (by simp [atM]))
    have n₃ := exclude _ ms _ hkm (.inl (by simp [offk,atK]))
    have n₄ := exclude _ hk _ hm (.inl (by simp [offk,atK]))
    have n₅ := exclude _ hk _ hkm (.inr (by simp [atM]))
    have n₆ := exclude _ hm _ hkm (.inl (by simp [offk,atK]))
    have a₁ := lower s
    have a₂ := lower (toggleAt k s)
    have a₃ := lower (toggleAt m s)
    have a₄ := lower (toggleAt m (toggleAt k s))
    unfold faceTotal
    omega
  have weak := average_gap _ _ all
  rw [face_average nd ck cm a] at weak
  unfold a at weak
  rw [face_average nd ci cj g] at weak
  obtain ⟨s,ms⟩ := init
  have pos := List.length_pos_of_mem ms
  change 3 * (xs.map g).sum ≤ -(xs.length : Int) at heavy
  omega

theorem Turns.flip_i (turn : Turns F i j s) : Turns F i j (toggleAt i s) := by
  unfold Turns faceTotal at *
  rw [toggle_inverse]
  omega

theorem Turns.flip_j (ne : j ≠ i) (turn : Turns F i j s) :
    Turns F i j (toggleAt j s) := by
  unfold Turns faceTotal at *
  rw [← toggle_comm ne,toggle_inverse,toggle_inverse]
  omega

theorem Turns.background (ne : j ≠ i) (turn : Turns F i j s)
    (fr : Frozen [i,j] s t) : Turns F i j t := by
  refine toggle_spans (U := Turns F i j) ?_ turn fr
  intro y hy k mk
  simp at mk
  rcases mk with rfl|rfl
  · exact hy.flip_i
  · exact hy.flip_j ne


theorem Turns.swap (ne : j ≠ i) (h : Turns F i j s) : Turns F j i s := by
  have eq : signProd F j i = signProd F i j := by
    funext t
    exact Int.mul_comm _ _
  unfold Turns faceTotal at *
  rw [eq,← toggle_comm ne]
  omega

theorem Turns.shape (turn : Turns F i j s)
    (si : spin F (toggleAt i s) i = -spin F s i)
    (sj : spin F (toggleAt j s) j = -spin F s j)
    (ti : spin F (toggleAt j (toggleAt i s)) i = -spin F (toggleAt j s) i)
    (tj : spin F (toggleAt j (toggleAt i s)) j = -spin F (toggleAt i s) j)
    (active : s i ≠ F s i) :
    s j = F s j ∧ toggleAt i s j ≠ F (toggleAt i s) j ∧
      toggleAt j s i = F (toggleAt j s) i := by
  have on : spin F s i = 1 := ite_eq_left active
  unfold Turns faceTotal signProd at turn
  rw [si,sj,ti,tj] at turn
  rcases curl_algebra _ _ _ _ (unit_spin _ _ _) (unit_spin _ _ _) (unit_spin _ _ _)
    (unit_spin _ _ _) turn with ⟨_,b,e,d⟩|⟨a,_,_,_⟩
  · exact ⟨spin_off b,spin_pos e,spin_off d⟩
  · omega

theorem Turns.other (turn : Turns F i j s)
    (si : spin F (toggleAt i s) i = -spin F s i)
    (sj : spin F (toggleAt j s) j = -spin F s j)
    (ti : spin F (toggleAt j (toggleAt i s)) i = -spin F (toggleAt j s) i)
    (tj : spin F (toggleAt j (toggleAt i s)) j = -spin F (toggleAt i s) j)
    (stop : s i = F s i) : s j ≠ F s j := by
  have off : spin F s i = -1 := ite_eq_right (not_not.mpr stop)
  unfold Turns faceTotal signProd at turn
  rw [si,sj,ti,tj] at turn
  rcases curl_algebra _ _ _ _ (unit_spin _ _ _) (unit_spin _ _ _) (unit_spin _ _ _)
    (unit_spin _ _ _) turn with ⟨a,_,_,_⟩|⟨_,b,_,_⟩
  · omega
  · exact spin_pos b

end


variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {fs : List (Ten.Face V)}
  {T : Bits G v x l c → Prop} {σ : Bits G v x l c} {i k : K G v x l c}

/-- 按起点实际活跃的那一位决定方形的起步方向。 -/
def Setup.squareLoop (P : Setup G v x l f c) (fs : List (Ten.Face V))
    (T : Bits G v x l c → Prop) (s : Bits G v x l c) (i j : K G v x l c) :=
  P.orbit4 fs T s i j ∨ P.orbit4 fs T s j i

theorem Setup.loop_of_turns (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs)
    (live : ∀ s, T s → P.live s)
    (amount : ∀ s, T s → ∀ i ∈ P.bc, P.net fs s i = if s i ≠ P.out s i then 5 else 0)
    (fix : ∀ s, T s → ∀ i ∈ P.bc, T (toggleAt i s) ∧ P.out (toggleAt i s) i = P.out s i)
    (mi : i ∈ P.bc) (mk : k ∈ P.bc) (ne : k ≠ i) (hs : T σ)
    (turn : Turns P.out i k σ) :
    P.squareLoop fs T σ i k := by
  have anti s (h : T s) j (m : j ∈ P.bc) := spin_neg (fix s h j m).2
  have cross s (h : T s) i k (u : i ∈ P.bc) (v : k ∈ P.bc) (d : k ≠ i) :
      spin P.out (toggleAt k (toggleAt i s)) i = -spin P.out (toggleAt k s) i := by
    rw [toggle_comm d]
    exact anti _ (fix s h k v).1 _ u
  have go {s : Bits G v x l c} {i k} (mi : i ∈ P.bc) (mk : k ∈ P.bc)
      (ne : k ≠ i) (hs : T s) (a : Turns P.out i k s) (si : s i ≠ P.out s i) :
      P.orbit4 fs T s i k := by
    obtain ⟨sk,rk,yi⟩ := a.shape (anti _ hs _ mi) (anti _ hs _ mk)
      (cross _ hs _ _ mi mk ne) (anti _ (fix _ hs i mi).1 _ mk) si
    let r := toggleAt i s
    let y := toggleAt k s
    let t := toggleAt k r
    have sync : t = toggleAt i y := toggle_comm ne s
    have hr : T r := (fix _ hs i mi).1
    have hy : T y := (fix _ hs k mk).1
    have ht : T t := (fix _ hr k mk).1
    have flips (z : Bits G v x l c) (m : T z) (a) (ma : a ∈ P.bc) :
        toggleAt a z a = P.out (toggleAt a z) a ↔ z a ≠ P.out z a := by
      rw [(fix z m a ma).2,show toggleAt a z a = !z a from set_at _ _ _]
      cases z a <;> cases P.out z a <;> decide
    have ri : r i = P.out r i := (flips _ hs i mi).mpr si
    have yk : y k ≠ P.out y k := fun e => (flips _ hs k mk).mp e sk
    have tk : t k = P.out t k := (flips _ hr k mk).mpr rk
    have ti : t i ≠ P.out t i := by
      rw [sync]
      exact fun e => (flips _ hy i mi).mp e yi
    have back : y = toggleAt i t := by rw [sync,toggle_inverse]
    have cycle : P.orbit4 fs T s i k :=
      ⟨P.make_arc surface live amount mi mk ne hs hr rfl si sk ri rk,
       P.make_arc surface live amount mk mi (Ne.symm ne) hr ht rfl rk ri tk ti,
       P.make_arc surface live amount mi mk ne ht hy back ti tk yi yk,
       P.make_arc surface live amount mk mi (Ne.symm ne) hy hs (toggle_inverse k s).symm yk yi sk si⟩
    exact cycle
  by_cases first : σ i ≠ P.out σ i
  · exact .inl (go mi mk ne hs turn first)
  · have next := turn.other (anti _ hs _ mi) (anti _ hs _ mk)
      (cross _ hs _ _ mi mk ne) (anti _ (fix _ hs i mi).1 _ mk) (not_not.mp first)
    exact .inr (go mk mi (Ne.symm ne) hs (turn.swap ne) next)

noncomputable def splicePair {I : Type} (i j : I) (u w : I → Bool) (z : I) :=
  if z = i ∨ z = j then w z else u z

theorem splice_background {I : Type} {i j k m : I} {u w : I → Bool}
    (h : Frozen [i,j,k,m] u w) :
    Frozen [i,j] u (splicePair i j u w) ∧ Frozen [k,m] w (splicePair i j u w) := by
  constructor
  · intro z off
    simp at off
    simp [splicePair,off]
  · intro z off
    unfold splicePair
    split
    · rfl
    · exact (h z (by simp_all)).symm


/-- 任一指定切片中都能选两对不同的背景。互补方向的两份背景任意拼接，
    每个格点同时落在两个有向方形上，每条弧都带原图上的十步来源证明。 -/
theorem Setup.shared_faces (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (square : ∀ i ∈ P.bc, P.square fs i)
    (seed : T σ) (live : ∀ s, T s → P.live s)
    (closed : ∀ s, T s → ∀ i ∈ P.bc, T (fire P.out s i))
    (no : ∀ i ∈ P.bc, ∀ b, ¬ Edge P.bc P.out T i b i (!b))
    (four : P.bc.length = 4) :
    ∃ i j k m, P.bc.Perm [i,j,k,m] ∧
      ∃ u r w y : Bits G v x l c, Separate k m u r ∧ Separate i j w y ∧
        ∀ a ∈ [u,r], ∀ b ∈ [w,y],
          let s := splicePair i j a b
          Frozen P.bc σ s ∧ T s ∧ P.squareLoop fs T s i j ∧ P.squareLoop fs T s k m := by
  let U := fun s => Frozen P.bc σ s
  let xs := Sieve.restrictTo (Fixed.switchCube P.keys) U
  have nd : xs.Nodup := (Fixed.cube_nodup P.key_nd).filter _
  have table (s) : s ∈ xs ↔ Frozen P.bc σ s := by
    unfold xs
    rw [Clauses.mem_restrict]
    exact ⟨And.right,fun h => ⟨Fixed.cube_total P.key_mem s,h⟩⟩
  have init : ∃ s, s ∈ xs := ⟨σ,(table _).mpr (fun _ _ => rfl)⟩
  have sat := (P.square_density surface square ⟨_,seed⟩ live closed no).2 four
  have amount := fun s h i m => ((sat s h).2 i m).1
  have fix := fun s h i m => ((sat s h).2 i m).2
  have full := (P.square_saturated surface square live closed no four seed).1
  have zero (s) (ms : s ∈ xs) : (P.bc.map (spin P.out s)).sum = 0 := by
    rw [spin_total,(sat _ (full _ ((table _).mp ms))).1,four]
    decide
  obtain ⟨i,j,k,m,perm,h₁,h₂⟩ := shared_signs four zero
  have uniq := perm.nodup_iff.mp P.bc_nd
  simp only [List.nodup_cons,List.mem_cons,not_or] at uniq
  have ji : j ≠ i := Ne.symm uniq.1.1
  have mk : m ≠ k := Ne.symm uniq.2.2.1.1
  have mi : i ∈ P.bc := perm.mem_iff.mpr (by simp)
  have mj : j ∈ P.bc := perm.mem_iff.mpr (by simp)
  have kk : k ∈ P.bc := perm.mem_iff.mpr (by simp)
  have mm : m ∈ P.bc := perm.mem_iff.mpr (by simp)
  have toggle z (mz : z ∈ P.bc) s (hs : s ∈ xs) : toggleAt z s ∈ xs := by
    apply (table _).mpr
    intro p off
    exact (set_off _ _ (show p ≠ z from fun e => off (e.symm ▸ mz))).trans
      ((table s).mp hs p off)
  obtain ⟨u,hu,v,hv,uv,gu,gv⟩ :=
    two_backgrounds nd init mk (toggle _ mi) (toggle _ mj) (toggle _ kk) (toggle _ mm) h₁
  obtain ⟨w,hw,y,hy,wy,gw,gy⟩ :=
    two_backgrounds nd init ji (toggle _ kk) (toggle _ mm) (toggle _ mi) (toggle _ mj) h₂
  refine ⟨i,j,k,m,perm,u,v,w,y,uv,wy,?_⟩
  intro a ha b hb
  have left : a ∈ xs ∧ Turns P.out i j a := by
    simp at ha
    rcases ha with rfl|rfl
    · exact ⟨hu,gu⟩
    · exact ⟨hv,gv⟩
  have right : b ∈ xs ∧ Turns P.out k m b := by
    simp at hb
    rcases hb with rfl|rfl
    · exact ⟨hw,gw⟩
    · exact ⟨hy,gy⟩
  have fa := (table _).mp left.1
  have fb := (table _).mp right.1
  have same : Frozen [i,j,k,m] a b := fun z off =>
    (fb z (mt perm.mem_iff.mp off)).trans (fa z (mt perm.mem_iff.mp off)).symm
  obtain ⟨ga,gb⟩ := splice_background same
  have fz : Frozen P.bc σ (splicePair i j a b) := by
    intro z off
    have ni : z ≠ i := fun e => off (e.symm ▸ mi)
    have nj : z ≠ j := fun e => off (e.symm ▸ mj)
    exact (ga _ (by simp [ni,nj])).trans (fa z off)
  have inT := full _ fz
  exact ⟨fz,inT,P.loop_of_turns surface live amount fix mi mj ji inT (left.2.background ji ga),
    P.loop_of_turns surface live amount fix kk mm mk inT (right.2.background mk gb)⟩


/-- 选出的两对背景给出四个互不相同的共同起点。 -/
theorem splice_nodup {I : Type} {i j k m : I} {u r w y : I → Bool}
    (nd : [i,j,k,m].Nodup) (left : Separate k m u r) (right : Separate i j w y) :
    [splicePair i j u w,splicePair i j u y,splicePair i j r w,splicePair i j r y].Nodup := by
  have ki : k ≠ i := by intro e; subst k; simp at nd
  have kj : k ≠ j := by intro e; subst k; simp at nd
  have mi : m ≠ i := by intro e; subst m; simp at nd
  have mj : m ≠ j := by intro e; subst m; simp at nd
  have horiz (p : I → Bool) : splicePair i j p w ≠ splicePair i j p y := by
    intro e
    rcases right with h|h
    · exact h (by simpa [splicePair] using congrFun e i)
    · exact h (by simpa [splicePair] using congrFun e j)
  have vert (p q : I → Bool) : splicePair i j u p ≠ splicePair i j r q := by
    intro e
    rcases left with h|h
    · exact h (by simpa [splicePair,ki,kj] using congrFun e k)
    · exact h (by simpa [splicePair,mi,mj] using congrFun e m)
  simp [horiz,vert]

end Xinghan.Joint
