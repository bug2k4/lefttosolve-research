import Mathlib.Algebra.Group.Prod
import Mathlib.Data.Int.Basic

/-!
Two outer distance levels of binary branches. Costs are upper bounds
relative to the leaf count. A cost of -1 saves at least one mark.

This checks the inductive profile construction. The interpretation of the
profiles as distance observations in an unrooted tree is in LeafBound.md.
Prepared for bug2k4 with OpenAI Codex and GPT-6.3 Astra.
-/

namespace LeafBound

abbrev Pair := ℕ × ℕ
abbrev Table := Pair → ℤ → Prop

def shift (gap : ℕ) (p : Pair) : Pair :=
  if gap = 0 then p else if gap = 1 then (0, p.1) else (0, 0)

/-- At a fork the shorter child's two levels must be aligned with the taller
child's levels. Distinct aligned pairs suffice to separate different sides. -/
def join (L R : Table) (gap : ℕ) : Table := fun v c =>
  ∃ x y a b, L x a ∧ R y b ∧ x ≠ shift gap y ∧
    v = x + shift gap y ∧ a + b ≤ c

def straight (T : Table) : Prop :=
  T (0,0) (-1) ∧ T (0,0) 0 ∧ T (1,0) 0 ∧ T (0,1) 0 ∧ T (1,1) 1

def rich (T : Table) : Prop :=
  (∃ x y z : Pair, T x 0 ∧ T y 0 ∧ T z 0 ∧
    0 < x.1 ∧ x.1 = y.1 ∧ x ≠ y ∧ x.1 ≠ z.1 ∧ z ≠ 0) ∧
  (∃ w, T w (-1) ∧ 0 < w.1)

def good (T : Table) := straight T ∨ rich T

def side (T : Table) : Prop :=
  (∃ x y : Pair, T x 0 ∧ T y 0 ∧ x.1 ≠ y.1) ∧ (∃ w, T w (-1))

lemma chooseTwo {x y : Pair} (h : x ≠ y) (z : Pair) : x ≠ z ∨ y ≠ z := by
  by_cases e : x = z
  · exact Or.inr (fun f => h (e.trans f.symm))
  · exact Or.inl e

lemma three {T : Table} (h : good T) (x y : Pair) :
    ∃ t, T t 0 ∧ x ≠ t ∧ y ≠ t := by
  have aux (a b c : Pair) (ha : T a 0) (hb : T b 0) (hc : T c 0)
      (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
      ∃ t, T t 0 ∧ x ≠ t ∧ y ≠ t := by
    by_cases xa : x = a
    · rcases chooseTwo hbc y with h | h
      · exact ⟨b,hb,xa ▸ hab,Ne.symm h⟩
      · exact ⟨c,hc,xa ▸ hac,Ne.symm h⟩
    by_cases ya : y = a
    · rcases chooseTwo hbc x with h | h
      · exact ⟨b,hb,Ne.symm h,ya ▸ hab⟩
      · exact ⟨c,hc,Ne.symm h,ya ▸ hac⟩
    exact ⟨a,ha,xa,ya⟩
  rcases h with ⟨_,h0,h1,h2,_⟩ | ⟨⟨a,b,c,ha,hb,hc,_,e,n,f,_⟩,_⟩
  · exact aux _ _ _ h0 h1 h2 (by decide) (by decide) (by decide)
  · exact aux _ _ _ ha hb hc n (fun u => f (congrArg Prod.fst u))
      (fun u => f (e.trans (congrArg Prod.fst u)))

lemma smaller {T : Table} (h : good T) : side T := by
  rcases h with ⟨s,_,p,q,_⟩ | ⟨⟨x,_,z,a,_,c,_,_,_,f,_⟩,w,d,_⟩
  · exact ⟨⟨_,_,p,q,by decide⟩,_,s⟩
  · exact ⟨⟨x,z,a,c,f⟩,w,d⟩

lemma vary {T : Table} (h : side T) (n : ℕ) :
    ∃ y, T y 0 ∧ n ≠ y.1 := by
  obtain ⟨⟨x,y,hx,hy,e⟩,_⟩ := h
  by_cases a : n = x.1
  · exact ⟨y,hy,fun b => e (a.symm.trans b)⟩
  · exact ⟨x,hx,a⟩

lemma positive {T : Table} (h : good T) :
    ∃ x z : Pair, T x 0 ∧ T z 0 ∧ 0 < x.1 ∧ x.1 ≠ z.1 ∧ z ≠ 0 := by
  rcases h with ⟨_,_,p,q,_⟩ | ⟨⟨x,_,z,a,_,b,f,_,_,g,i⟩,_⟩
  · exact ⟨_,_,p,q,by decide,by decide,by decide⟩
  · exact ⟨_,_,a,b,f,g,i⟩

lemma joint {L R : Table} {x y : Pair} {a b c : ℤ} (l : L x a) (r : R y b)
    (n : x ≠ y) (h : a+b ≤ c) : join L R 0 (x+y) c :=
  ⟨x,y,a,b,l,r,n,rfl,h⟩

def flexible (T : Table) : Prop :=
  (∃ x y : Pair, T x 0 ∧ T y 0 ∧ 0 < x.1 ∧ x.1 = y.1 ∧ x ≠ y) ∧
  (∃ w, T w (-1) ∧ 0 < w.1)

lemma weaken {T : Table} (h : rich T) : flexible T := by
  obtain ⟨⟨x,y,_,a,b,_,p,e,n,_,_⟩,s⟩ := h
  exact ⟨⟨x,y,a,b,p,e,n⟩,s⟩

lemma symJoin (L R : Table) : join L R 0 = join R L 0 := by
  funext v c
  apply propext
  constructor
  · rintro ⟨x,y,a,b,hx,hy,n,e,m⟩
    exact ⟨y,x,b,a,hy,hx,Ne.symm n,e.trans (Prod.ext (Nat.add_comm _ _) (Nat.add_comm _ _)), by omega⟩
  · rintro ⟨x,y,a,b,hx,hy,n,e,m⟩
    exact ⟨y,x,b,a,hy,hx,Ne.symm n,e.trans (Prod.ext (Nat.add_comm _ _) (Nat.add_comm _ _)), by omega⟩


/-- Two distinct positive choices at the same top count suffice on one
side. The other side can avoid both and can vary its top count. -/
lemma equalRich {L R : Table} (l : flexible L) (r : good R) : rich (join L R 0) := by
  obtain ⟨⟨x,y,hx,hy,p,e,n⟩,_⟩ := l
  obtain ⟨t,ht,xt,yt⟩ := three r x y
  obtain ⟨u,hu,tu⟩ := vary (smaller r) t.1
  have mk (z : Pair) (hz : L z 0) (q : z.1 = x.1) (zu : z ≠ u) :
      (join L R 0) (z+u) 0 ∧ (x+t).1 ≠ (z+u).1 ∧ z+u ≠ 0 := by
    refine ⟨joint hz hu zu (by decide), ?_, ?_⟩
    · change x.1 + t.1 ≠ z.1 + u.1
      omega
    · intro he
      have hh := congrArg Prod.fst he
      change z.1 + u.1 = 0 at hh
      omega
  have pick : ∃ v, join L R 0 v 0 ∧ (x+t).1 ≠ v.1 ∧ v ≠ 0 := by
    rcases chooseTwo n u with i | i
    · exact ⟨x+u,mk x hx rfl i⟩
    · exact ⟨y+u,mk y hy e.symm i⟩
  constructor
  · obtain ⟨v,hv,nv,pv⟩ := pick
    refine ⟨x+t,y+t,v,joint hx ht xt (by decide),joint hy ht yt (by decide),hv,
      ?_,?_,fun a => n (Prod.ext (Nat.add_right_cancel (congrArg Prod.fst a))
        (Nat.add_right_cancel (congrArg Prod.snd a))),nv,pv⟩
    · change 0 < x.1 + t.1
      omega
    · exact congrArg (· + t.1) e
  · obtain ⟨w,hw⟩ := (smaller r).2
    rcases chooseTwo n w with i | i
    · exact ⟨_,joint hx hw i (by decide),Nat.add_pos_left p _⟩
    · exact ⟨_,joint hy hw i (by decide),Nat.add_pos_left (e ▸ p) _⟩

lemma equal {L R : Table} (l : good L) (r : good R) : rich (join L R 0) := by
  rcases l with l | l
  · rcases r with r | r
    · obtain ⟨le,lo,lp,lq,_⟩ := l
      obtain ⟨re,ro,rp,rq,_⟩ := r
      exact ⟨⟨_,_,_,joint lp ro (by decide) (by decide),joint lp rq (by decide) (by decide),
        joint lq ro (by decide) (by decide),by decide,rfl,by decide,by decide,by decide⟩,
        _,joint lp re (by decide) (by decide),by decide⟩
    · rw [symJoin]
      exact equalRich (weaken r) (.inl l)
  · exact equalRich (weaken l) r

lemma one {L R : Table} (l : good L) (r : side R) : rich (join L R 1) := by
  obtain ⟨x,z,hx,hz,p,n,z0⟩ := positive l
  obtain ⟨t,ht,zt⟩ := vary r z.2
  obtain ⟨⟨u,v,hu,hv,uv⟩,w,hw⟩ := r
  have neq (t : Pair) : x ≠ shift 1 t := by
    intro h
    have e : x.1 = 0 := congrArg Prod.fst h
    omega
  have nz : z ≠ shift 1 t := fun h => zt (congrArg Prod.snd h)
  constructor
  · refine ⟨x+shift 1 u,x+shift 1 v,z+shift 1 t,⟨x,u,0,0,hx,hu,neq u,rfl,by decide⟩,
      ⟨x,v,0,0,hx,hv,neq v,rfl,by decide⟩,⟨z,t,0,0,hz,ht,nz,rfl,by decide⟩,p,rfl,?_,n,?_⟩
    · intro h
      exact uv (Nat.add_left_cancel (congrArg Prod.snd h))
    · intro h
      have ha : z.1 = 0 := congrArg Prod.fst h
      have hb : z.2 + t.1 = 0 := congrArg Prod.snd h
      exact z0 (Prod.ext ha (show z.2 = 0 by omega))
  · exact ⟨x+shift 1 w,⟨x,w,0,-1,hx,hw,neq w,rfl,by decide⟩,p⟩

lemma far {L R : Table} (l : good L) (r : side R) {g : ℕ} (gg : 2 ≤ g) :
    rich (join L R g) := by
  obtain ⟨w,hw⟩ := r.2
  have sh : shift g w = 0 := by
    simp [shift, show g ≠ 0 by omega, show g ≠ 1 by omega]
  have useCost {x : Pair} {a b : ℤ} (h : L x a) (n : x ≠ 0) (k : a - 1 ≤ b) :
      join L R g x b :=
    ⟨x,w,a,-1,h,hw,by rwa [sh],by rw [sh]; rfl,by omega⟩
  have save : ∃ t, join L R g t (-1) ∧ 0 < t.1 := by
    obtain ⟨t,_,ht,_,p,_,_⟩ := positive l
    exact ⟨t,useCost ht (fun h => (Nat.ne_of_gt p) (congrArg Prod.fst h)) (by decide),p⟩
  refine ⟨?_,save⟩
  rcases l with ⟨_,_,p,q,pq⟩ | ⟨⟨x,y,z,hx,hy,hz,a,b,c,d,e⟩,_⟩
  · exact ⟨_,_,_,useCost p (by decide) (by decide),useCost pq (by decide) (by decide),
      useCost q (by decide) (by decide),by decide,rfl,by decide,by decide,by decide⟩
  · have ne : x.1 ≠ 0 := Nat.ne_of_gt a
    exact ⟨x,y,z,useCost hx (fun h => ne (congrArg Prod.fst h)) (by decide),
      useCost hy (fun h => ne (b.trans (congrArg Prod.fst h))) (by decide),
      useCost hz e (by decide),a,b,c,d,e⟩

/-- A positive gap always preserves two alternatives with the same positive
top count. The shorter branch only needs one plan that saves a mark. -/
lemma uneven {L R : Table} (l : straight L ∨ flexible L) (r : ∃ t, R t (-1))
    {g : ℕ} (gg : 0 < g) : flexible (join L R g) := by
  obtain ⟨t,ht⟩ := r
  let u := shift g t
  have zu : u.1 = 0 := by
    simp [u,shift,Nat.ne_of_gt gg]
    split <;> rfl
  have mk {x : Pair} {a b : ℤ} (h : L x a) (p : 0 < x.1) (c : a-1 ≤ b) :
      join L R g (x+u) b :=
    ⟨x,t,a,-1,h,ht,fun e => Nat.ne_of_gt p ((congrArg Prod.fst e).trans zu),rfl,by omega⟩
  have pair : ∃ x y a, L x 0 ∧ L y a ∧ a ≤ 1 ∧ 0 < x.1 ∧ x.1 = y.1 ∧ x ≠ y := by
    rcases l with ⟨_,_,p,_,q⟩ | ⟨⟨x,y,hx,hy,p,e,n⟩,_⟩
    · exact ⟨_,_,_,p,q,by decide,by decide,rfl,by decide⟩
    · exact ⟨_,_,_,hx,hy,by decide,p,e,n⟩
  obtain ⟨x,y,a,hx,hy,c,p,e,n⟩ := pair
  exact ⟨⟨x+u,y+u,mk hx p (by decide),mk hy (e ▸ p) (by omega),Nat.add_pos_left p _,
    congrArg (· + u.1) e,fun f => n (Prod.ext (Nat.add_right_cancel (congrArg Prod.fst f))
      (Nat.add_right_cancel (congrArg Prod.snd f)))⟩,
    x+u,mk hx p (by decide),Nat.add_pos_left p _⟩

/-- All rooted non-singleton binary trees, ordered by child heights. -/
inductive Branch where
  | edge
  | cherry
  | stem (child : Branch)
  | withLeaf (tall : Branch)
  | fork (tall other : Branch)

def height : Branch → ℕ
  | .edge | .cherry => 1
  | .stem t | .withLeaf t | .fork t _ => height t + 1

lemma height_pos (t : Branch) : 0 < height t := by
  cases t <;> simp [height]

/-- At equal positive heights the two children cannot both carry a
restriction. A legal equal-height fork clears the restriction. -/
def flag : Branch → Bool
  | .edge => false
  | .cherry => true
  | .stem t | .withLeaf t => flag t
  | .fork a b => if height a = height b then false else flag a || flag b

def legal : Branch → Prop
  | .edge | .cherry => True
  | .stem t | .withLeaf t => legal t
  | .fork a b => legal a ∧ legal b ∧ height b ≤ height a ∧
      (height a = height b → flag a = false ∨ flag b = false)

def tip : Table := fun v c => ∃ a : ℕ, a ≤ 1 ∧ v = (a,0) ∧ (a : ℤ)-1 ≤ c

def plans : Branch → Table
  | .edge => fun v c => v.1 ≤ 1 ∧ v.2 ≤ 1 ∧ (v.1 : ℤ) + v.2 - 1 ≤ c
  | .cherry => fun v c => v.1 = 1 ∧ v.2 ≤ 1 ∧ (v.2 : ℤ) - 1 ≤ c
  | .stem t => plans t
  | .withLeaf t => join (plans t) tip (height t)
  | .fork t u => join (plans t) (plans u) (height t - height u)

def isPath : Branch → Prop
  | .edge => True
  | .stem t => isPath t
  | _ => False

def fits (T : Table) (b : Bool) : Prop := if b then flexible T else rich T

lemma fitsFlex {T : Table} {b : Bool} (h : fits T b) : flexible T := by
  cases b
  · exact weaken h
  · exact h

def valid (t : Branch) :=
  (isPath t ∧ straight (plans t) ∧ flag t = false) ∨
    (¬isPath t ∧ fits (plans t) (flag t))

lemma available {t : Branch} (h : valid t) : straight (plans t) ∨ flexible (plans t) :=
  h.imp (fun k => k.2.1) (fun k => fitsFlex k.2)

lemma regular {t : Branch} (h : valid t) (e : flag t = false) : good (plans t) := by
  rcases h with ⟨_,s,_⟩ | ⟨_,s⟩
  · exact .inl s
  · rw [e] at s
    exact .inr s

lemma reserve {t : Branch} (h : valid t) : ∃ x, plans t x (-1) := by
  rcases available h with ⟨s,_⟩ | ⟨_,w,d,_⟩
  · exact ⟨_,s⟩
  · exact ⟨w,d⟩

lemma different {L R : Table} {g : ℕ} (l : good L) (r : side R) (n : 0 < g) :
    rich (join L R g) := by
  by_cases e : g = 1
  · rw [e]
    exact one l r
  · exact far l r (by omega)

theorem profiles (t : Branch) (o : legal t) : valid t := by
  induction t with
  | edge => exact .inl ⟨trivial,by unfold straight plans; decide,rfl⟩
  | cherry =>
    refine .inr ⟨id,?_⟩
    change flexible (plans .cherry)
    exact ⟨⟨(1,0),(1,1),by rw [plans]; decide,by rw [plans]; decide,by decide,rfl,by decide⟩,
      (1,0),by rw [plans]; decide,by decide⟩
  | stem t ih => exact ih o
  | withLeaf t ih =>
    have st : side tip :=
      ⟨⟨(0,0),(1,0),⟨0,by decide,rfl,by decide⟩,⟨1,by decide,rfl,by decide⟩,by decide⟩,
        (0,0),⟨0,by decide,rfl,by decide⟩⟩
    have h := ih o
    refine .inr ⟨id,?_⟩
    rw [plans,flag]
    cases e : flag t
    · exact different (regular h e) st (height_pos t)
    · exact uneven (available h) st.2 (height_pos t)
  | fork a b ih jh =>
    obtain ⟨oa,ob,d,allowed⟩ := o
    have l := ih oa
    have r := jh ob
    refine .inr ⟨id,?_⟩
    rw [plans,flag]
    by_cases e : height a = height b
    · rw [if_pos e,e,Nat.sub_self]
      change rich (join (plans a) (plans b) 0)
      rcases allowed e with ha | hb
      · rw [symJoin]
        rcases available r with s | f
        · exact equal (.inl s) (regular l ha)
        · exact equalRich f (regular l ha)
      · rcases available l with s | f
        · exact equal (.inl s) (regular r hb)
        · exact equalRich f (regular r hb)
    · rw [if_neg e]
      have g : 0 < height a - height b := by omega
      cases ha : flag a <;> cases hb : flag b
      · exact different (regular l ha) (smaller (regular r hb)) g
      all_goals exact uneven (available l) (reserve r) g

/-- With two centers, take positive profiles on both sides. A nonpath
half leaves a unit of budget for the parity adjustment. -/
theorem twoCenters {a b : Branch} (ha : legal a) (hb : legal b) (na : ¬isPath a) :
    ∃ x y, plans a x (-1) ∧ plans b y 0 ∧ 0 < x.1 ∧ 0 < y.1 := by
  have f : flexible (plans a) := fitsFlex (((profiles a ha).resolve_left
    (fun h => na h.1)).2)
  obtain ⟨x,hx,p⟩ := f.2
  rcases available (profiles b hb) with ⟨_,_,u,_⟩ | ⟨⟨y,_,hy,_,q,_⟩,_⟩
  · exact ⟨x,_,hx,u,p,by decide⟩
  · exact ⟨x,y,hx,hy,p,q⟩

/-- Two full-height branches can use distinct positive choices without
exceeding the budget when the first is not a rooted path. -/
theorem twoFull {a b : Branch} (ha : legal a) (hb : legal b) (na : ¬isPath a) :
    ∃ x y, plans a x 0 ∧ plans b y 0 ∧ 0 < x.1 ∧ 0 < y.1 ∧ x ≠ y := by
  have f : flexible (plans a) := fitsFlex (((profiles a ha).resolve_left
    (fun h => na h.1)).2)
  obtain ⟨⟨x,z,hx,hz,p,e,n⟩,_⟩ := f
  obtain ⟨_,y,_,hy,_,q⟩ := twoCenters ha hb na
  rcases chooseTwo n y with i | i
  · exact ⟨x,y,hx,hy,p,q,i⟩
  · exact ⟨z,y,hz,hy,e ▸ p,q,i⟩

/-- When all three are full height, put an ordinary branch last.
If the tree has a nonpath branch, choose it first. -/
theorem threeFull {a b c : Branch} (ha : legal a) (hb : legal b) (hc : legal c)
    (na : ¬isPath a) (fc : flag c = false) :
    ∃ x y z, plans a x 0 ∧ plans b y 0 ∧ plans c z 0 ∧ 0 < x.1 ∧ 0 < y.1 ∧
      x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  obtain ⟨x,y,hx,hy,p,q,i⟩ := twoFull ha hb na
  obtain ⟨z,hz,j,k⟩ := three (regular (profiles c hc) fc) x y
  exact ⟨x,y,z,hx,hy,hz,p,q,i,j,k⟩

/-- Two path branches can spend one extra unit when a third branch saves
one. Its aligned first coordinate vanishes, either by a height gap or
by choosing zero on a third path of the same height. -/
theorem twoPaths {L R T : Table} (l : straight L) (r : straight R) (g : ℕ)
    (h : ∃ t, T t (-1) ∧ (shift g t).1 = 0) :
    ∃ x y z, L x 0 ∧ R y 1 ∧ T z (-1) ∧ 0 < x.1 ∧ 0 < y.1 ∧
      x ≠ y ∧ x ≠ shift g z ∧ y ≠ shift g z := by
  obtain ⟨t,ht,zt⟩ := h
  have aux (b : ℕ) : ((1,b) : Pair) ≠ shift g t := by
    intro e
    have := (congrArg Prod.fst e).trans zt
    exact Nat.one_ne_zero this
  exact ⟨_,_,_,l.2.2.1,r.2.2.2.2,ht,by decide,by decide,by decide,aux 0,aux 1⟩

#print axioms LeafBound.profiles
#print axioms LeafBound.twoCenters
#print axioms LeafBound.twoFull
#print axioms LeafBound.threeFull
#print axioms LeafBound.twoPaths
end LeafBound
