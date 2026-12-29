import EffectiveMackeyGleason.FineCellsBase

namespace EffectiveMackeyGleason.FineGrid

set_option maxHeartbeats 40000000

theorem rows256to272 : Segment 256 272 :=
  (join (join (join (join (single (j:=256) ⟨fineDigits 256, by decide +kernel⟩)
    (single (j:=257) ⟨fineDigits 257, by decide +kernel⟩))
    (join (single (j:=258) ⟨fineDigits 258, by decide +kernel⟩)
    (single (j:=259) ⟨fineDigits 259, by decide +kernel⟩)))
    (join (join (single (j:=260) ⟨fineDigits 260, by decide +kernel⟩)
    (single (j:=261) ⟨fineDigits 261, by decide +kernel⟩))
    (join (single (j:=262) ⟨fineDigits 262, by decide +kernel⟩)
    (single (j:=263) ⟨fineDigits 263, by decide +kernel⟩))))
    (join (join (join (single (j:=264) ⟨fineDigits 264, by decide +kernel⟩)
    (single (j:=265) ⟨fineDigits 265, by decide +kernel⟩))
    (join (single (j:=266) ⟨fineDigits 266, by decide +kernel⟩)
    (single (j:=267) ⟨fineDigits 267, by decide +kernel⟩)))
    (join (join (single (j:=268) ⟨fineDigits 268, by decide +kernel⟩)
    (single (j:=269) ⟨fineDigits 269, by decide +kernel⟩))
    (join (single (j:=270) ⟨fineDigits 270, by decide +kernel⟩)
    (single (j:=271) ⟨fineDigits 271, by decide +kernel⟩)))))

theorem rows272to288 : Segment 272 288 :=
  (join (join (join (join (single (j:=272) ⟨fineDigits 272, by decide +kernel⟩)
    (single (j:=273) ⟨fineDigits 273, by decide +kernel⟩))
    (join (single (j:=274) ⟨fineDigits 274, by decide +kernel⟩)
    (single (j:=275) ⟨fineDigits 275, by decide +kernel⟩)))
    (join (join (single (j:=276) ⟨fineDigits 276, by decide +kernel⟩)
    (single (j:=277) ⟨fineDigits 277, by decide +kernel⟩))
    (join (single (j:=278) ⟨fineDigits 278, by decide +kernel⟩)
    (single (j:=279) ⟨fineDigits 279, by decide +kernel⟩))))
    (join (join (join (single (j:=280) ⟨fineDigits 280, by decide +kernel⟩)
    (single (j:=281) ⟨fineDigits 281, by decide +kernel⟩))
    (join (single (j:=282) ⟨fineDigits 282, by decide +kernel⟩)
    (single (j:=283) ⟨fineDigits 283, by decide +kernel⟩)))
    (join (join (single (j:=284) ⟨fineDigits 284, by decide +kernel⟩)
    (single (j:=285) ⟨fineDigits 285, by decide +kernel⟩))
    (join (single (j:=286) ⟨fineDigits 286, by decide +kernel⟩)
    (single (j:=287) ⟨fineDigits 287, by decide +kernel⟩)))))

theorem rows256to288 : Segment 256 288 :=
  (join rows256to272 rows272to288)

theorem rows288to304 : Segment 288 304 :=
  (join (join (join (join (single (j:=288) ⟨fineDigits 288, by decide +kernel⟩)
    (single (j:=289) ⟨fineDigits 289, by decide +kernel⟩))
    (join (single (j:=290) ⟨fineDigits 290, by decide +kernel⟩)
    (single (j:=291) ⟨fineDigits 291, by decide +kernel⟩)))
    (join (join (single (j:=292) ⟨fineDigits 292, by decide +kernel⟩)
    (single (j:=293) ⟨fineDigits 293, by decide +kernel⟩))
    (join (single (j:=294) ⟨fineDigits 294, by decide +kernel⟩)
    (single (j:=295) ⟨fineDigits 295, by decide +kernel⟩))))
    (join (join (join (single (j:=296) ⟨fineDigits 296, by decide +kernel⟩)
    (single (j:=297) ⟨fineDigits 297, by decide +kernel⟩))
    (join (single (j:=298) ⟨fineDigits 298, by decide +kernel⟩)
    (single (j:=299) ⟨fineDigits 299, by decide +kernel⟩)))
    (join (join (single (j:=300) ⟨fineDigits 300, by decide +kernel⟩)
    (single (j:=301) ⟨fineDigits 301, by decide +kernel⟩))
    (join (single (j:=302) ⟨fineDigits 302, by decide +kernel⟩)
    (single (j:=303) ⟨fineDigits 303, by decide +kernel⟩)))))

theorem rows304to320 : Segment 304 320 :=
  (join (join (join (join (single (j:=304) ⟨fineDigits 304, by decide +kernel⟩)
    (single (j:=305) ⟨fineDigits 305, by decide +kernel⟩))
    (join (single (j:=306) ⟨fineDigits 306, by decide +kernel⟩)
    (single (j:=307) ⟨fineDigits 307, by decide +kernel⟩)))
    (join (join (single (j:=308) ⟨fineDigits 308, by decide +kernel⟩)
    (single (j:=309) ⟨fineDigits 309, by decide +kernel⟩))
    (join (single (j:=310) ⟨fineDigits 310, by decide +kernel⟩)
    (single (j:=311) ⟨fineDigits 311, by decide +kernel⟩))))
    (join (join (join (single (j:=312) ⟨fineDigits 312, by decide +kernel⟩)
    (single (j:=313) ⟨fineDigits 313, by decide +kernel⟩))
    (join (single (j:=314) ⟨fineDigits 314, by decide +kernel⟩)
    (single (j:=315) ⟨fineDigits 315, by decide +kernel⟩)))
    (join (join (single (j:=316) ⟨fineDigits 316, by decide +kernel⟩)
    (single (j:=317) ⟨fineDigits 317, by decide +kernel⟩))
    (join (single (j:=318) ⟨fineDigits 318, by decide +kernel⟩)
    (single (j:=319) ⟨fineDigits 319, by decide +kernel⟩)))))

theorem rows288to320 : Segment 288 320 :=
  (join rows288to304 rows304to320)

theorem rows256to320 : Segment 256 320 :=
  (join rows256to288 rows288to320)

theorem rows320to336 : Segment 320 336 :=
  (join (join (join (join (single (j:=320) ⟨fineDigits 320, by decide +kernel⟩)
    (single (j:=321) ⟨fineDigits 321, by decide +kernel⟩))
    (join (single (j:=322) ⟨fineDigits 322, by decide +kernel⟩)
    (single (j:=323) ⟨fineDigits 323, by decide +kernel⟩)))
    (join (join (single (j:=324) ⟨fineDigits 324, by decide +kernel⟩)
    (single (j:=325) ⟨fineDigits 325, by decide +kernel⟩))
    (join (single (j:=326) ⟨fineDigits 326, by decide +kernel⟩)
    (single (j:=327) ⟨fineDigits 327, by decide +kernel⟩))))
    (join (join (join (single (j:=328) ⟨fineDigits 328, by decide +kernel⟩)
    (single (j:=329) ⟨fineDigits 329, by decide +kernel⟩))
    (join (single (j:=330) ⟨fineDigits 330, by decide +kernel⟩)
    (single (j:=331) ⟨fineDigits 331, by decide +kernel⟩)))
    (join (join (single (j:=332) ⟨fineDigits 332, by decide +kernel⟩)
    (single (j:=333) ⟨fineDigits 333, by decide +kernel⟩))
    (join (single (j:=334) ⟨fineDigits 334, by decide +kernel⟩)
    (single (j:=335) ⟨fineDigits 335, by decide +kernel⟩)))))

theorem rows336to352 : Segment 336 352 :=
  (join (join (join (join (single (j:=336) ⟨fineDigits 336, by decide +kernel⟩)
    (single (j:=337) ⟨fineDigits 337, by decide +kernel⟩))
    (join (single (j:=338) ⟨fineDigits 338, by decide +kernel⟩)
    (single (j:=339) ⟨fineDigits 339, by decide +kernel⟩)))
    (join (join (single (j:=340) ⟨fineDigits 340, by decide +kernel⟩)
    (single (j:=341) ⟨fineDigits 341, by decide +kernel⟩))
    (join (single (j:=342) ⟨fineDigits 342, by decide +kernel⟩)
    (single (j:=343) ⟨fineDigits 343, by decide +kernel⟩))))
    (join (join (join (single (j:=344) ⟨fineDigits 344, by decide +kernel⟩)
    (single (j:=345) ⟨fineDigits 345, by decide +kernel⟩))
    (join (single (j:=346) ⟨fineDigits 346, by decide +kernel⟩)
    (single (j:=347) ⟨fineDigits 347, by decide +kernel⟩)))
    (join (join (single (j:=348) ⟨fineDigits 348, by decide +kernel⟩)
    (single (j:=349) ⟨fineDigits 349, by decide +kernel⟩))
    (join (single (j:=350) ⟨fineDigits 350, by decide +kernel⟩)
    (single (j:=351) ⟨fineDigits 351, by decide +kernel⟩)))))

theorem rows320to352 : Segment 320 352 :=
  (join rows320to336 rows336to352)

theorem rows352to368 : Segment 352 368 :=
  (join (join (join (join (single (j:=352) ⟨fineDigits 352, by decide +kernel⟩)
    (single (j:=353) ⟨fineDigits 353, by decide +kernel⟩))
    (join (single (j:=354) ⟨fineDigits 354, by decide +kernel⟩)
    (single (j:=355) ⟨fineDigits 355, by decide +kernel⟩)))
    (join (join (single (j:=356) ⟨fineDigits 356, by decide +kernel⟩)
    (single (j:=357) ⟨fineDigits 357, by decide +kernel⟩))
    (join (single (j:=358) ⟨fineDigits 358, by decide +kernel⟩)
    (single (j:=359) ⟨fineDigits 359, by decide +kernel⟩))))
    (join (join (join (single (j:=360) ⟨fineDigits 360, by decide +kernel⟩)
    (single (j:=361) ⟨fineDigits 361, by decide +kernel⟩))
    (join (single (j:=362) ⟨fineDigits 362, by decide +kernel⟩)
    (single (j:=363) ⟨fineDigits 363, by decide +kernel⟩)))
    (join (join (single (j:=364) ⟨fineDigits 364, by decide +kernel⟩)
    (single (j:=365) ⟨fineDigits 365, by decide +kernel⟩))
    (join (single (j:=366) ⟨fineDigits 366, by decide +kernel⟩)
    (single (j:=367) ⟨fineDigits 367, by decide +kernel⟩)))))

theorem rows368to384 : Segment 368 384 :=
  (join (join (join (join (single (j:=368) ⟨fineDigits 368, by decide +kernel⟩)
    (single (j:=369) ⟨fineDigits 369, by decide +kernel⟩))
    (join (single (j:=370) ⟨fineDigits 370, by decide +kernel⟩)
    (single (j:=371) ⟨fineDigits 371, by decide +kernel⟩)))
    (join (join (single (j:=372) ⟨fineDigits 372, by decide +kernel⟩)
    (single (j:=373) ⟨fineDigits 373, by decide +kernel⟩))
    (join (single (j:=374) ⟨fineDigits 374, by decide +kernel⟩)
    (single (j:=375) ⟨fineDigits 375, by decide +kernel⟩))))
    (join (join (join (single (j:=376) ⟨fineDigits 376, by decide +kernel⟩)
    (single (j:=377) ⟨fineDigits 377, by decide +kernel⟩))
    (join (single (j:=378) ⟨fineDigits 378, by decide +kernel⟩)
    (single (j:=379) ⟨fineDigits 379, by decide +kernel⟩)))
    (join (join (single (j:=380) ⟨fineDigits 380, by decide +kernel⟩)
    (single (j:=381) ⟨fineDigits 381, by decide +kernel⟩))
    (join (single (j:=382) ⟨fineDigits 382, by decide +kernel⟩)
    (single (j:=383) ⟨fineDigits 383, by decide +kernel⟩)))))

theorem rows352to384 : Segment 352 384 :=
  (join rows352to368 rows368to384)

theorem rows320to384 : Segment 320 384 :=
  (join rows320to352 rows352to384)

theorem rows256to384 : Segment 256 384 :=
  (join rows256to320 rows320to384)

theorem rows384to400 : Segment 384 400 :=
  (join (join (join (join (single (j:=384) ⟨fineDigits 384, by decide +kernel⟩)
    (single (j:=385) ⟨fineDigits 385, by decide +kernel⟩))
    (join (single (j:=386) ⟨fineDigits 386, by decide +kernel⟩)
    (single (j:=387) ⟨fineDigits 387, by decide +kernel⟩)))
    (join (join (single (j:=388) ⟨fineDigits 388, by decide +kernel⟩)
    (single (j:=389) ⟨fineDigits 389, by decide +kernel⟩))
    (join (single (j:=390) ⟨fineDigits 390, by decide +kernel⟩)
    (single (j:=391) ⟨fineDigits 391, by decide +kernel⟩))))
    (join (join (join (single (j:=392) ⟨fineDigits 392, by decide +kernel⟩)
    (single (j:=393) ⟨fineDigits 393, by decide +kernel⟩))
    (join (single (j:=394) ⟨fineDigits 394, by decide +kernel⟩)
    (single (j:=395) ⟨fineDigits 395, by decide +kernel⟩)))
    (join (join (single (j:=396) ⟨fineDigits 396, by decide +kernel⟩)
    (single (j:=397) ⟨fineDigits 397, by decide +kernel⟩))
    (join (single (j:=398) ⟨fineDigits 398, by decide +kernel⟩)
    (single (j:=399) ⟨fineDigits 399, by decide +kernel⟩)))))

theorem rows400to416 : Segment 400 416 :=
  (join (join (join (join (single (j:=400) ⟨fineDigits 400, by decide +kernel⟩)
    (single (j:=401) ⟨fineDigits 401, by decide +kernel⟩))
    (join (single (j:=402) ⟨fineDigits 402, by decide +kernel⟩)
    (single (j:=403) ⟨fineDigits 403, by decide +kernel⟩)))
    (join (join (single (j:=404) ⟨fineDigits 404, by decide +kernel⟩)
    (single (j:=405) ⟨fineDigits 405, by decide +kernel⟩))
    (join (single (j:=406) ⟨fineDigits 406, by decide +kernel⟩)
    (single (j:=407) ⟨fineDigits 407, by decide +kernel⟩))))
    (join (join (join (single (j:=408) ⟨fineDigits 408, by decide +kernel⟩)
    (single (j:=409) ⟨fineDigits 409, by decide +kernel⟩))
    (join (single (j:=410) ⟨fineDigits 410, by decide +kernel⟩)
    (single (j:=411) ⟨fineDigits 411, by decide +kernel⟩)))
    (join (join (single (j:=412) ⟨fineDigits 412, by decide +kernel⟩)
    (single (j:=413) ⟨fineDigits 413, by decide +kernel⟩))
    (join (single (j:=414) ⟨fineDigits 414, by decide +kernel⟩)
    (single (j:=415) ⟨fineDigits 415, by decide +kernel⟩)))))

theorem rows384to416 : Segment 384 416 :=
  (join rows384to400 rows400to416)

theorem rows416to432 : Segment 416 432 :=
  (join (join (join (join (single (j:=416) ⟨fineDigits 416, by decide +kernel⟩)
    (single (j:=417) ⟨fineDigits 417, by decide +kernel⟩))
    (join (single (j:=418) ⟨fineDigits 418, by decide +kernel⟩)
    (single (j:=419) ⟨fineDigits 419, by decide +kernel⟩)))
    (join (join (single (j:=420) ⟨fineDigits 420, by decide +kernel⟩)
    (single (j:=421) ⟨fineDigits 421, by decide +kernel⟩))
    (join (single (j:=422) ⟨fineDigits 422, by decide +kernel⟩)
    (single (j:=423) ⟨fineDigits 423, by decide +kernel⟩))))
    (join (join (join (single (j:=424) ⟨fineDigits 424, by decide +kernel⟩)
    (single (j:=425) ⟨fineDigits 425, by decide +kernel⟩))
    (join (single (j:=426) ⟨fineDigits 426, by decide +kernel⟩)
    (single (j:=427) ⟨fineDigits 427, by decide +kernel⟩)))
    (join (join (single (j:=428) ⟨fineDigits 428, by decide +kernel⟩)
    (single (j:=429) ⟨fineDigits 429, by decide +kernel⟩))
    (join (single (j:=430) ⟨fineDigits 430, by decide +kernel⟩)
    (single (j:=431) ⟨fineDigits 431, by decide +kernel⟩)))))

theorem rows432to448 : Segment 432 448 :=
  (join (join (join (join (single (j:=432) ⟨fineDigits 432, by decide +kernel⟩)
    (single (j:=433) ⟨fineDigits 433, by decide +kernel⟩))
    (join (single (j:=434) ⟨fineDigits 434, by decide +kernel⟩)
    (single (j:=435) ⟨fineDigits 435, by decide +kernel⟩)))
    (join (join (single (j:=436) ⟨fineDigits 436, by decide +kernel⟩)
    (single (j:=437) ⟨fineDigits 437, by decide +kernel⟩))
    (join (single (j:=438) ⟨fineDigits 438, by decide +kernel⟩)
    (single (j:=439) ⟨fineDigits 439, by decide +kernel⟩))))
    (join (join (join (single (j:=440) ⟨fineDigits 440, by decide +kernel⟩)
    (single (j:=441) ⟨fineDigits 441, by decide +kernel⟩))
    (join (single (j:=442) ⟨fineDigits 442, by decide +kernel⟩)
    (single (j:=443) ⟨fineDigits 443, by decide +kernel⟩)))
    (join (join (single (j:=444) ⟨fineDigits 444, by decide +kernel⟩)
    (single (j:=445) ⟨fineDigits 445, by decide +kernel⟩))
    (join (single (j:=446) ⟨fineDigits 446, by decide +kernel⟩)
    (single (j:=447) ⟨fineDigits 447, by decide +kernel⟩)))))

theorem rows416to448 : Segment 416 448 :=
  (join rows416to432 rows432to448)

theorem rows384to448 : Segment 384 448 :=
  (join rows384to416 rows416to448)

theorem rows448to464 : Segment 448 464 :=
  (join (join (join (join (single (j:=448) ⟨fineDigits 448, by decide +kernel⟩)
    (single (j:=449) ⟨fineDigits 449, by decide +kernel⟩))
    (join (single (j:=450) ⟨fineDigits 450, by decide +kernel⟩)
    (single (j:=451) ⟨fineDigits 451, by decide +kernel⟩)))
    (join (join (single (j:=452) ⟨fineDigits 452, by decide +kernel⟩)
    (single (j:=453) ⟨fineDigits 453, by decide +kernel⟩))
    (join (single (j:=454) ⟨fineDigits 454, by decide +kernel⟩)
    (single (j:=455) ⟨fineDigits 455, by decide +kernel⟩))))
    (join (join (join (single (j:=456) ⟨fineDigits 456, by decide +kernel⟩)
    (single (j:=457) ⟨fineDigits 457, by decide +kernel⟩))
    (join (single (j:=458) ⟨fineDigits 458, by decide +kernel⟩)
    (single (j:=459) ⟨fineDigits 459, by decide +kernel⟩)))
    (join (join (single (j:=460) ⟨fineDigits 460, by decide +kernel⟩)
    (single (j:=461) ⟨fineDigits 461, by decide +kernel⟩))
    (join (single (j:=462) ⟨fineDigits 462, by decide +kernel⟩)
    (single (j:=463) ⟨fineDigits 463, by decide +kernel⟩)))))

theorem rows464to480 : Segment 464 480 :=
  (join (join (join (join (single (j:=464) ⟨fineDigits 464, by decide +kernel⟩)
    (single (j:=465) ⟨fineDigits 465, by decide +kernel⟩))
    (join (single (j:=466) ⟨fineDigits 466, by decide +kernel⟩)
    (single (j:=467) ⟨fineDigits 467, by decide +kernel⟩)))
    (join (join (single (j:=468) ⟨fineDigits 468, by decide +kernel⟩)
    (single (j:=469) ⟨fineDigits 469, by decide +kernel⟩))
    (join (single (j:=470) ⟨fineDigits 470, by decide +kernel⟩)
    (single (j:=471) ⟨fineDigits 471, by decide +kernel⟩))))
    (join (join (join (single (j:=472) ⟨fineDigits 472, by decide +kernel⟩)
    (single (j:=473) ⟨fineDigits 473, by decide +kernel⟩))
    (join (single (j:=474) ⟨fineDigits 474, by decide +kernel⟩)
    (single (j:=475) ⟨fineDigits 475, by decide +kernel⟩)))
    (join (join (single (j:=476) ⟨fineDigits 476, by decide +kernel⟩)
    (single (j:=477) ⟨fineDigits 477, by decide +kernel⟩))
    (join (single (j:=478) ⟨fineDigits 478, by decide +kernel⟩)
    (single (j:=479) ⟨fineDigits 479, by decide +kernel⟩)))))

theorem rows448to480 : Segment 448 480 :=
  (join rows448to464 rows464to480)

theorem rows480to496 : Segment 480 496 :=
  (join (join (join (join (single (j:=480) ⟨fineDigits 480, by decide +kernel⟩)
    (single (j:=481) ⟨fineDigits 481, by decide +kernel⟩))
    (join (single (j:=482) ⟨fineDigits 482, by decide +kernel⟩)
    (single (j:=483) ⟨fineDigits 483, by decide +kernel⟩)))
    (join (join (single (j:=484) ⟨fineDigits 484, by decide +kernel⟩)
    (single (j:=485) ⟨fineDigits 485, by decide +kernel⟩))
    (join (single (j:=486) ⟨fineDigits 486, by decide +kernel⟩)
    (single (j:=487) ⟨fineDigits 487, by decide +kernel⟩))))
    (join (join (join (single (j:=488) ⟨fineDigits 488, by decide +kernel⟩)
    (single (j:=489) ⟨fineDigits 489, by decide +kernel⟩))
    (join (single (j:=490) ⟨fineDigits 490, by decide +kernel⟩)
    (single (j:=491) ⟨fineDigits 491, by decide +kernel⟩)))
    (join (join (single (j:=492) ⟨fineDigits 492, by decide +kernel⟩)
    (single (j:=493) ⟨fineDigits 493, by decide +kernel⟩))
    (join (single (j:=494) ⟨fineDigits 494, by decide +kernel⟩)
    (single (j:=495) ⟨fineDigits 495, by decide +kernel⟩)))))

theorem rows496to512 : Segment 496 512 :=
  (join (join (join (join (single (j:=496) ⟨fineDigits 496, by decide +kernel⟩)
    (single (j:=497) ⟨fineDigits 497, by decide +kernel⟩))
    (join (single (j:=498) ⟨fineDigits 498, by decide +kernel⟩)
    (single (j:=499) ⟨fineDigits 499, by decide +kernel⟩)))
    (join (join (single (j:=500) ⟨fineDigits 500, by decide +kernel⟩)
    (single (j:=501) ⟨fineDigits 501, by decide +kernel⟩))
    (join (single (j:=502) ⟨fineDigits 502, by decide +kernel⟩)
    (single (j:=503) ⟨fineDigits 503, by decide +kernel⟩))))
    (join (join (join (single (j:=504) ⟨fineDigits 504, by decide +kernel⟩)
    (single (j:=505) ⟨fineDigits 505, by decide +kernel⟩))
    (join (single (j:=506) ⟨fineDigits 506, by decide +kernel⟩)
    (single (j:=507) ⟨fineDigits 507, by decide +kernel⟩)))
    (join (join (single (j:=508) ⟨fineDigits 508, by decide +kernel⟩)
    (single (j:=509) ⟨fineDigits 509, by decide +kernel⟩))
    (join (single (j:=510) ⟨fineDigits 510, by decide +kernel⟩)
    (single (j:=511) ⟨fineDigits 511, by decide +kernel⟩)))))

theorem rows480to512 : Segment 480 512 :=
  (join rows480to496 rows496to512)

theorem rows448to512 : Segment 448 512 :=
  (join rows448to480 rows480to512)

theorem rows384to512 : Segment 384 512 :=
  (join rows384to448 rows448to512)

theorem rows256to512 : Segment 256 512 :=
  (join rows256to384 rows384to512)

end EffectiveMackeyGleason.FineGrid
