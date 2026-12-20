/* eslint-disable */
/* global Environment */
/**
 * trystero 0.21.5 (nostr strategy), MIT, (c) Dan Motzenbecker, https://github.com/dmotz/trystero
 * Vendored in one file because of the changes marked with "SST".
 */
import { schnorr, utils } from '@noble/secp256k1'

const {floor, random, sin} = Math;

const libName = 'Trystero';

const alloc = (n, f) => Array(n).fill().map(f);

const charSet = '0123456789AaBbCcDdEeFfGgHhIiJjKkLlMmNnOoPpQqRrSsTtUuVvWwXxYyZz';

const genId = n =>
  alloc(n, () => charSet[floor(random() * charSet.length)]).join('');

const selfId = genId(20);

const all = Promise.all.bind(Promise);

const isBrowser = typeof window !== 'undefined';

const {entries, fromEntries, keys} = Object;

const noOp = () => {};

const mkErr = msg => new Error(`${libName}: ${msg}`);

const encoder = new TextEncoder();
const decoder = new TextDecoder();

const encodeBytes = txt => encoder.encode(txt);

const decodeBytes = buffer => decoder.decode(buffer);

const toHex = buffer =>
  buffer.reduce((a, c) => a + c.toString(16).padStart(2, '0'), '');

const topicPath = (...parts) => parts.join('@');

const shuffle = (xs, seed) => {
  const a = [...xs];
  const rand = () => {
    const x = sin(seed++) * 10_000;
    return x - floor(x)
  };

  let i = a.length;

  while (i) {
    const j = floor(rand() * i--)
    ;[a[i], a[j]] = [a[j], a[i]];
  }

  return a
};

const getRelays = (config, defaults, defaultN, deriveFromAppId) => {
  const relayUrls =
    config.relayUrls ||
    (shuffle(defaults, strToNum(config.appId)) );

  return relayUrls.slice(
    0,
    config.relayUrls
      ? config.relayUrls.length
      : config.relayRedundancy || defaultN
  )
};

const toJson = JSON.stringify;

const fromJson = JSON.parse;

const strToNum = (str, limit = Number.MAX_SAFE_INTEGER) =>
  str.split('').reduce((a, c) => a + c.charCodeAt(0), 0) % limit;

const defaultRetryMs = 3333;
const socketRetryPeriods = {};

// SST: rewritten. iOS Safari leaves sockets hanging in CONNECTING or open but dead, without firing `onclose`
const maxRetryMs = 60000;
const socketConnectTimeout = 10000; // give up on a socket which hangs in CONNECTING
const socketSilenceTimeout = 30000; // relays answer each event, an unanswered one for this long means the socket is dead
const socketProbeTimeout = 5000; // same, but after a resume
const socketResumeDelay = 400; // let iOS bring its network back up before using it

/**
 * @param {string} url
 * @param {(data: string) => void} onMessage
 * @param {(client: any) => void} onOpen fires on every open, also after a reconnect
 */
const makeSocket = (url, onMessage, onOpen) => {
  const client = {socket: null, url, subs: new Map()};
  // one promise for all attempts, a relay which fails its first connect is still used once it is up
  let setReady;
  client.ready = new Promise(res => (setReady = res));
  let connectStart = 0;
  let unansweredSince = 0;
  let silenceTimeout = socketSilenceTimeout;
  let retryTimeout;
  let resumeTimeout;
  let isIdle = false;

  const drop = () => {
    clearTimeout(retryTimeout);
    const socket = client.socket;
    if (!socket) return
    client.socket = null;
    socket.onopen = socket.onmessage = socket.onclose = null;
    socket.close();
  };

  const retry = () => {
    drop();
    socketRetryPeriods[url] ??= defaultRetryMs;
    retryTimeout = setTimeout(init, socketRetryPeriods[url]);
    socketRetryPeriods[url] = Math.min(socketRetryPeriods[url] * 2, maxRetryMs);
  };

  const init = () => {
    drop();
    isIdle = false;
    connectStart = Date.now();
    unansweredSince = 0;
    silenceTimeout = socketSilenceTimeout;
    const socket = client.socket = new WebSocket(url);
    socket.onclose = retry;
    socket.onmessage = e => {
      unansweredSince = 0;
      silenceTimeout = socketSilenceTimeout;
      socketRetryPeriods[url] = defaultRetryMs;
      onMessage(e.data);
    };
    socket.onopen = () => {
      onOpen(client);
      setReady(client);
    };
  };

  client.send = data => {
    if (client.socket?.readyState === 1) {
      unansweredSince ||= Date.now();
      client.socket.send(data);
    }
  };

  // no subscription left: close until the next one
  client.sleep = () => {
    isIdle = true;
    drop();
  };
  client.wake = () => {
    if (isIdle) init();
  };

  const resume = () => {
    if (isIdle) return
    if (client.socket?.readyState === 1) {
      unansweredSince = 0;
      silenceTimeout = socketProbeTimeout;
      onOpen(client); // subscribes again, which the relay has to answer
    } else {
      socketRetryPeriods[url] = defaultRetryMs;
      init();
    }
  };

  setInterval(() => {
    const now = Date.now();
    if (client.socket?.readyState === 0 && socketConnectTimeout < now - connectStart) retry();
    if (client.socket?.readyState === 1 && unansweredSince && silenceTimeout < now - unansweredSince) retry();
  }, 3000);

  if (isBrowser) {
    const onResume = () => {
      clearTimeout(resumeTimeout);
      if (document.visibilityState === 'visible') resumeTimeout = setTimeout(resume, socketResumeDelay);
    };
    document.addEventListener('visibilitychange', onResume);
    addEventListener('online', onResume);
  }

  init();

  return client
};

const algo = 'AES-GCM';
const strToSha1 = {};

const pack = buff => btoa(String.fromCharCode.apply(null, new Uint8Array(buff)));

const unpack = packed => {
  const str = atob(packed);
  return new Uint8Array(str.length).map((_, i) => str.charCodeAt(i)).buffer
};

const sha1 = async str =>
  // eslint-disable-next-line require-atomic-updates
  (strToSha1[str] ||= Array.from(
    new Uint8Array(await crypto.subtle.digest('SHA-1', encodeBytes(str)))
  )
    .map(b => b.toString(36))
    .join(''));

const genKey = async (secret, appId, roomId) =>
  crypto.subtle.importKey(
    'raw',
    await crypto.subtle.digest(
      {name: 'SHA-256'},
      encodeBytes(`${secret}:${appId}:${roomId}`)
    ),
    {name: algo},
    false,
    ['encrypt', 'decrypt']
  );

const joinChar = '$';
const ivJoinChar = ',';

const encrypt = async (keyP, plaintext) => {
  const iv = crypto.getRandomValues(new Uint8Array(16));

  return (
    iv.join(ivJoinChar) +
    joinChar +
    pack(
      await crypto.subtle.encrypt(
        {name: algo, iv},
        await keyP,
        encodeBytes(plaintext)
      )
    )
  )
};

const decrypt = async (keyP, raw) => {
  const [iv, c] = raw.split(joinChar);

  return decodeBytes(
    await crypto.subtle.decrypt(
      {name: algo, iv: new Uint8Array(iv.split(ivJoinChar))},
      await keyP,
      unpack(c)
    )
  )
};

const iceTimeout = 5000;
const iceStateEvent = 'icegatheringstatechange';
const offerType = 'offer';
const answerType = 'answer';

var initPeer = (initiator, {rtcConfig, rtcPolyfill, turnConfig}) => {
  const pc = new (rtcPolyfill || RTCPeerConnection)({
    iceServers: defaultIceServers.concat(turnConfig || []),
    ...rtcConfig
  });

  const handlers = {};
  let makingOffer = false;
  let isSettingRemoteAnswerPending = false;
  let dataChannel = null;

  const setupDataChannel = channel => {
    channel.binaryType = 'arraybuffer';
    channel.bufferedAmountLowThreshold = 0xffff;
    channel.onmessage = e => handlers.data?.(e.data);
    channel.onopen = () => handlers.connect?.();
    channel.onclose = () => handlers.close?.();
    channel.onerror = err => handlers.error?.(err);
  };

  const waitForIceGathering = pc =>
    Promise.race([
      new Promise(res => {
        const checkState = () => {
          if (pc.iceGatheringState === 'complete') {
            pc.removeEventListener(iceStateEvent, checkState);
            res();
          }
        };

        pc.addEventListener(iceStateEvent, checkState);
        checkState();
      }),
      new Promise(res => setTimeout(res, iceTimeout))
    ]).then(() => ({
      type: pc.localDescription.type,
      sdp: pc.localDescription.sdp.replace(/a=ice-options:trickle\s\n/g, '')
    }));

  if (initiator) {
    dataChannel = pc.createDataChannel('data');
    setupDataChannel(dataChannel);
  } else {
    pc.ondatachannel = ({channel}) => {
      dataChannel = channel;
      setupDataChannel(channel);
    };
  }

  pc.onnegotiationneeded = async () => {
    try {
      makingOffer = true;
      await pc.setLocalDescription();
      const offer = await waitForIceGathering(pc);

      handlers.signal?.(offer);
    } catch (err) {
      handlers.error?.(err);
    } finally {
      makingOffer = false;
    }
  };

  pc.onconnectionstatechange = () => {
    if (['disconnected', 'failed', 'closed'].includes(pc.connectionState)) {
      handlers.close?.();
    }
  };

  pc.ontrack = e => {
    handlers.track?.(e.track, e.streams[0]);
    handlers.stream?.(e.streams[0]);
  };

  pc.onremovestream = e => handlers.stream?.(e.stream);

  if (initiator) {
    if (!pc.canTrickleIceCandidates) {
      pc.onnegotiationneeded();
    }
  }

  return {
    created: Date.now(),

    connection: pc,

    get channel() {
      return dataChannel
    },

    get isDead() {
      return pc.connectionState === 'closed'
    },

    async signal(sdp) {
      if (
        dataChannel?.readyState === 'open' &&
        !sdp.sdp?.includes('a=rtpmap')
      ) {
        return
      }

      try {
        if (sdp.type === offerType) {
          if (
            makingOffer ||
            (pc.signalingState !== 'stable' && !isSettingRemoteAnswerPending)
          ) {
            if (initiator) {
              return
            }

            await all([
              pc.setLocalDescription({type: 'rollback'}),
              pc.setRemoteDescription(sdp)
            ]);
          } else {
            await pc.setRemoteDescription(sdp);
          }

          await pc.setLocalDescription();
          const answer = await waitForIceGathering(pc);
          handlers.signal?.(answer);

          return answer
        } else if (sdp.type === answerType) {
          isSettingRemoteAnswerPending = true;
          try {
            await pc.setRemoteDescription(sdp);
          } finally {
            isSettingRemoteAnswerPending = false;
          }
        }
      } catch (err) {
        handlers.error?.(err);
      }
    },

    sendData: data => dataChannel.send(data),

    destroy: () => {
      dataChannel?.close();
      pc.close();
      makingOffer = false;
      isSettingRemoteAnswerPending = false;
    },

    setHandlers: newHandlers => Object.assign(handlers, newHandlers),

    offerPromise: initiator
      ? new Promise(
          res =>
            (handlers.signal = sdp => {
              if (sdp.type === offerType) {
                res(sdp);
              }
            })
        )
      : Promise.resolve(),

    addStream: stream =>
      stream.getTracks().forEach(track => pc.addTrack(track, stream)),

    removeStream: stream =>
      pc
        .getSenders()
        .filter(sender => stream.getTracks().includes(sender.track))
        .forEach(sender => pc.removeTrack(sender)),

    addTrack: (track, stream) => pc.addTrack(track, stream),

    removeTrack: track => {
      const sender = pc.getSenders().find(s => s.track === track);
      if (sender) {
        pc.removeTrack(sender);
      }
    },

    replaceTrack: (oldTrack, newTrack) => {
      const sender = pc.getSenders().find(s => s.track === oldTrack);
      if (sender) {
        return sender.replaceTrack(newTrack)
      }
    }
  }
};

const defaultIceServers = [
  ...alloc(3, (_, i) => `stun:stun${i || ''}.l.google.com:19302`),
  'stun:stun.cloudflare.com:3478'
].map(url => ({urls: url}));

const TypedArray = Object.getPrototypeOf(Uint8Array);
const typeByteLimit = 12;
const typeIndex = 0;
const nonceIndex = typeIndex + typeByteLimit;
const tagIndex = nonceIndex + 1;
const progressIndex = tagIndex + 1;
const payloadIndex = progressIndex + 1;
const chunkSize = 16 * 2 ** 10 - payloadIndex;
const oneByteMax = 0xff;
const buffLowEvent = 'bufferedamountlow';
const internalNs = ns => '@_' + ns;

var room = (onPeer, onPeerLeave, onSelfLeave) => {
  const peerMap = {};
  const actions = {};
  const actionsCache = {};
  const pendingTransmissions = {};
  const pendingPongs = {};
  const pendingStreamMetas = {};
  const pendingTrackMetas = {};
  const listeners = {
    onPeerJoin: noOp,
    onPeerLeave: noOp,
    onPeerStream: noOp,
    onPeerTrack: noOp
  };

  const iterate = (targets, f) =>
    (targets
      ? Array.isArray(targets)
        ? targets
        : [targets]
      : keys(peerMap)
    ).flatMap(id => {
      const peer = peerMap[id];

      if (!peer) {
        console.warn(`${libName}: no peer with id ${id} found`);
        return []
      }

      return f(id, peer)
    });

  const exitPeer = id => {
    if (!peerMap[id]) {
      return
    }

    delete peerMap[id];
    delete pendingTransmissions[id];
    delete pendingPongs[id];
    listeners.onPeerLeave(id);
    onPeerLeave(id);
  };

  const makeAction = type => {
    if (actions[type]) {
      return actionsCache[type]
    }

    if (!type) {
      throw mkErr('action type argument is required')
    }

    const typeBytes = encodeBytes(type);

    if (typeBytes.byteLength > typeByteLimit) {
      throw mkErr(
        `action type string "${type}" (${typeBytes.byteLength}b) exceeds ` +
          `byte limit (${typeByteLimit}). Hint: choose a shorter name.`
      )
    }

    const typeBytesPadded = new Uint8Array(typeByteLimit);
    typeBytesPadded.set(typeBytes);

    let nonce = 0;

    actions[type] = {
      onComplete: noOp,
      onProgress: noOp,

      setOnComplete: f => (actions[type] = {...actions[type], onComplete: f}),

      setOnProgress: f => (actions[type] = {...actions[type], onProgress: f}),

      send: async (data, targets, meta, onProgress) => {
        if (meta && typeof meta !== 'object') {
          throw mkErr('action meta argument must be an object')
        }

        const dataType = typeof data;

        if (dataType === 'undefined') {
          throw mkErr('action data cannot be undefined')
        }

        const isJson = dataType !== 'string';
        const isBlob = data instanceof Blob;
        const isBinary =
          isBlob || data instanceof ArrayBuffer || data instanceof TypedArray;

        if (meta && !isBinary) {
          throw mkErr('action meta argument can only be used with binary data')
        }

        const buffer = isBinary
          ? new Uint8Array(isBlob ? await data.arrayBuffer() : data)
          : encodeBytes(isJson ? toJson(data) : data);

        const metaEncoded = meta ? encodeBytes(toJson(meta)) : null;

        const chunkTotal =
          Math.ceil(buffer.byteLength / chunkSize) + (meta ? 1 : 0) || 1;

        const chunks = alloc(chunkTotal, (_, i) => {
          const isLast = i === chunkTotal - 1;
          const isMeta = meta && i === 0;
          const chunk = new Uint8Array(
            payloadIndex +
              (isMeta
                ? metaEncoded.byteLength
                : isLast
                  ? buffer.byteLength -
                    chunkSize * (chunkTotal - (meta ? 2 : 1))
                  : chunkSize)
          );

          chunk.set(typeBytesPadded);
          chunk.set([nonce], nonceIndex);
          chunk.set(
            [isLast | (isMeta << 1) | (isBinary << 2) | (isJson << 3)],
            tagIndex
          );
          chunk.set(
            [Math.round(((i + 1) / chunkTotal) * oneByteMax)],
            progressIndex
          );
          chunk.set(
            meta
              ? isMeta
                ? metaEncoded
                : buffer.subarray((i - 1) * chunkSize, i * chunkSize)
              : buffer.subarray(i * chunkSize, (i + 1) * chunkSize),
            payloadIndex
          );

          return chunk
        });

        nonce = (nonce + 1) & oneByteMax;

        return all(
          iterate(targets, async (id, peer) => {
            const {channel} = peer;
            let chunkN = 0;

            while (chunkN < chunkTotal) {
              const chunk = chunks[chunkN];

              if (channel.bufferedAmount > channel.bufferedAmountLowThreshold) {
                await new Promise(res => {
                  const next = () => {
                    channel.removeEventListener(buffLowEvent, next);
                    res();
                  };

                  channel.addEventListener(buffLowEvent, next);
                });
              }

              if (!peerMap[id]) {
                break
              }

              peer.sendData(chunk);
              chunkN++;
              onProgress?.(chunk[progressIndex] / oneByteMax, id, meta);
            }
          })
        )
      }
    };

    return (actionsCache[type] ||= [
      actions[type].send,
      actions[type].setOnComplete,
      actions[type].setOnProgress
    ])
  };

  const handleData = (id, data) => {
    const buffer = new Uint8Array(data);
    const type = decodeBytes(buffer.subarray(typeIndex, nonceIndex)).replaceAll(
      '\x00',
      ''
    );
    const [nonce] = buffer.subarray(nonceIndex, tagIndex);
    const [tag] = buffer.subarray(tagIndex, progressIndex);
    const [progress] = buffer.subarray(progressIndex, payloadIndex);
    const payload = buffer.subarray(payloadIndex);
    const isLast = !!(tag & 1);
    const isMeta = !!(tag & (1 << 1));
    const isBinary = !!(tag & (1 << 2));
    const isJson = !!(tag & (1 << 3));

    if (!actions[type]) {
      console.warn(
        `${libName}: received message with unregistered type (${type})`
      );
      return
    }

    pendingTransmissions[id] ||= {};
    pendingTransmissions[id][type] ||= {};

    const target = (pendingTransmissions[id][type][nonce] ||= {chunks: []});

    if (isMeta) {
      target.meta = fromJson(decodeBytes(payload));
    } else {
      target.chunks.push(payload);
    }

    actions[type].onProgress(progress / oneByteMax, id, target.meta);

    if (!isLast) {
      return
    }

    const full = new Uint8Array(
      target.chunks.reduce((a, c) => a + c.byteLength, 0)
    );

    target.chunks.reduce((a, c) => {
      full.set(c, a);
      return a + c.byteLength
    }, 0);

    delete pendingTransmissions[id][type][nonce];

    if (isBinary) {
      actions[type].onComplete(full, id, target.meta);
    } else {
      const text = decodeBytes(full);
      actions[type].onComplete(isJson ? fromJson(text) : text, id);
    }
  };

  const leave = async () => {
    await sendLeave('');
    await new Promise(res => setTimeout(res, 99));
    entries(peerMap).forEach(([id, peer]) => {
      peer.destroy();
      delete peerMap[id];
    });
    onSelfLeave();
  };

  const [sendPing, getPing] = makeAction(internalNs('ping'));
  const [sendPong, getPong] = makeAction(internalNs('pong'));
  const [sendSignal, getSignal] = makeAction(internalNs('signal'));
  const [sendStreamMeta, getStreamMeta] = makeAction(internalNs('stream'));
  const [sendTrackMeta, getTrackMeta] = makeAction(internalNs('track'));
  const [sendLeave, getLeave] = makeAction(internalNs('leave'));

  onPeer((peer, id) => {
    if (peerMap[id]) {
      return
    }

    peerMap[id] = peer;

    peer.setHandlers({
      data: d => handleData(id, d),
      stream: stream => {
        listeners.onPeerStream(stream, id, pendingStreamMetas[id]);
        delete pendingStreamMetas[id];
      },
      track: (track, stream) => {
        listeners.onPeerTrack(track, stream, id, pendingTrackMetas[id]);
        delete pendingTrackMetas[id];
      },
      signal: sdp => sendSignal(sdp, id),
      close: () => exitPeer(id),
      error: err => {
        console.error(err);
        exitPeer(id);
      }
    });

    listeners.onPeerJoin(id);
  });

  getPing((_, id) => sendPong('', id));

  getPong((_, id) => {
    pendingPongs[id]?.();
    delete pendingPongs[id];
  });

  getSignal((sdp, id) => peerMap[id]?.signal(sdp));

  getStreamMeta((meta, id) => (pendingStreamMetas[id] = meta));

  getTrackMeta((meta, id) => (pendingTrackMetas[id] = meta));

  getLeave((_, id) => exitPeer(id));

  if (isBrowser) {
    addEventListener('beforeunload', leave);
  }

  return {
    makeAction,

    leave,

    ping: async id => {
      if (!id) {
        throw mkErr('ping() must be called with target peer ID')
      }

      const start = Date.now();

      sendPing('', id);
      await new Promise(res => (pendingPongs[id] = res));
      return Date.now() - start
    },

    getPeers: () =>
      fromEntries(entries(peerMap).map(([id, peer]) => [id, peer.connection])),

    addStream: (stream, targets, meta) =>
      iterate(targets, async (id, peer) => {
        if (meta) {
          await sendStreamMeta(meta, id);
        }

        peer.addStream(stream);
      }),

    removeStream: (stream, targets) =>
      iterate(targets, (_, peer) => peer.removeStream(stream)),

    addTrack: (track, stream, targets, meta) =>
      iterate(targets, async (id, peer) => {
        if (meta) {
          await sendTrackMeta(meta, id);
        }

        peer.addTrack(track, stream);
      }),

    removeTrack: (track, targets) =>
      iterate(targets, (_, peer) => peer.removeTrack(track)),

    replaceTrack: (oldTrack, newTrack, targets, meta) =>
      iterate(targets, async (id, peer) => {
        if (meta) {
          await sendTrackMeta(meta, id);
        }

        peer.replaceTrack(oldTrack, newTrack);
      }),

    onPeerJoin: f => (listeners.onPeerJoin = f),

    onPeerLeave: f => (listeners.onPeerLeave = f),

    onPeerStream: f => (listeners.onPeerStream = f),

    onPeerTrack: f => (listeners.onPeerTrack = f)
  }
};

const poolSize = 20;
const announceIntervalMs = 5_333;
const offerTtl = 57_333;

var strategy = ({init, subscribe, announce}) => {
  const occupiedRooms = {};

  let didInit = false;
  let initPromises;
  let offerPool;
  let offerCleanupTimer;

  return (config, roomId, onJoinError) => {
    const {appId} = config;

    if (occupiedRooms[appId]?.[roomId]) {
      return occupiedRooms[appId][roomId]
    }

    const pendingOffers = {};
    const connectedPeers = {};
    const rootTopicPlaintext = topicPath(libName, appId, roomId);
    const rootTopicP = sha1(rootTopicPlaintext);
    const selfTopicP = sha1(topicPath(rootTopicPlaintext, selfId));
    const key = genKey(config.password || '', appId, roomId);

    const withKey = f => async signal => ({
      type: signal.type,
      sdp: await f(key, signal.sdp)
    });

    const toPlain = withKey(decrypt);
    const toCipher = withKey(encrypt);

    const makeOffer = () => initPeer(true, config);

    let didLeave = false;

    const connectPeer = (peer, peerId, relayId) => {
      // SST: still connecting while leaving the room
      if (didLeave) {
        peer.destroy();
        return
      }
      if (connectedPeers[peerId]) {
        if (connectedPeers[peerId] !== peer) {
          peer.destroy();
        }
        return
      }

      connectedPeers[peerId] = peer;
      onPeerConnect(peer, peerId);

      pendingOffers[peerId]?.forEach((peer, i) => {
        if (i !== relayId) {
          peer.destroy();
        }
      });
      delete pendingOffers[peerId];
    };

    const disconnectPeer = (peer, peerId) => {
      if (connectedPeers[peerId] === peer) {
        delete connectedPeers[peerId];
      }
    };

    const prunePendingOffer = (peerId, relayId) => {
      if (connectedPeers[peerId]) {
        return
      }

      const offer = pendingOffers[peerId]?.[relayId];

      if (offer) {
        delete pendingOffers[peerId][relayId];
        offer.destroy();
      }
    };

    const getOffers = n => {
      offerPool.push(...alloc(n, makeOffer));

      return all(
        offerPool
          .splice(0, n)
          .map(peer =>
            peer.offerPromise.then(toCipher).then(offer => ({peer, offer}))
          )
      )
    };

    const handleJoinError = (peerId, sdpType) =>
      onJoinError?.({
        error: `incorrect password (${config.password}) when decrypting ${sdpType}`,
        appId,
        peerId,
        roomId
      });

    const handleMessage = relayId => async (topic, msg, signalPeer) => {
      const [rootTopic, selfTopic] = await all([rootTopicP, selfTopicP]);

      if (topic !== rootTopic && topic !== selfTopic) {
        return
      }

      const {peerId, offer, answer, peer} =
        typeof msg === 'string' ? fromJson(msg) : msg;

      if (peerId === selfId || connectedPeers[peerId]) {
        return
      }

      if (peerId && !offer && !answer) {
        if (pendingOffers[peerId]?.[relayId]) {
          return
        }

        const [[{peer, offer}], topic] = await all([
          getOffers(1),
          sha1(topicPath(rootTopicPlaintext, peerId))
        ]);

        pendingOffers[peerId] ||= [];
        pendingOffers[peerId][relayId] = peer;

        setTimeout(
          () => prunePendingOffer(peerId, relayId),
          announceIntervals[relayId] * 0.9
        );

        peer.setHandlers({
          connect: () => connectPeer(peer, peerId, relayId),
          close: () => disconnectPeer(peer, peerId)
        });

        signalPeer(topic, toJson({peerId: selfId, offer}));
      } else if (offer) {
        const myOffer = pendingOffers[peerId]?.[relayId];

        if (myOffer && selfId > peerId) {
          return
        }

        const peer = initPeer(false, config);
        peer.setHandlers({
          connect: () => connectPeer(peer, peerId, relayId),
          close: () => disconnectPeer(peer, peerId)
        });

        let plainOffer;

        try {
          plainOffer = await toPlain(offer);
        } catch {
          handleJoinError(peerId, 'offer');
          return
        }

        if (peer.isDead) {
          return
        }

        const [topic, answer] = await all([
          sha1(topicPath(rootTopicPlaintext, peerId)),
          peer.signal(plainOffer)
        ]);

        signalPeer(
          topic,
          toJson({peerId: selfId, answer: await toCipher(answer)})
        );
      } else if (answer) {
        let plainAnswer;

        try {
          plainAnswer = await toPlain(answer);
        } catch (e) {
          handleJoinError(peerId, 'answer');
          return
        }

        if (peer) {
          peer.setHandlers({
            connect: () => connectPeer(peer, peerId, relayId),
            close: () => disconnectPeer(peer, peerId)
          });

          peer.signal(plainAnswer);
        } else {
          const peer = pendingOffers[peerId]?.[relayId];

          if (peer && !peer.isDead) {
            peer.signal(plainAnswer);
          }
        }
      }
    };

    if (!config) {
      throw mkErr('requires a config map as the first argument')
    }

    if (!appId && !config.firebaseApp) {
      throw mkErr('config map is missing appId field')
    }

    if (!roomId) {
      throw mkErr('roomId argument required')
    }

    if (!didInit) {
      const initRes = init(config);
      offerPool = alloc(poolSize, makeOffer);
      initPromises = Array.isArray(initRes) ? initRes : [initRes];
      didInit = true;
      offerCleanupTimer = setInterval(
        () =>
          (offerPool = offerPool.filter(peer => {
            const shouldLive = Date.now() - peer.created < offerTtl;

            if (!shouldLive) {
              peer.destroy();
            }

            return shouldLive
          })),
        offerTtl * 1.03
      );
    }

    const announceIntervals = initPromises.map(() => announceIntervalMs);
    const announceTimeouts = [];

    const unsubFns = initPromises.map(async (relayP, i) =>
      subscribe(
        await relayP,
        await rootTopicP,
        await selfTopicP,
        handleMessage(i),
        getOffers
      )
    );

    all([rootTopicP, selfTopicP]).then(([rootTopic, selfTopic]) => {
      const queueAnnounce = async (relay, i) => {
        const ms = await announce(relay, rootTopic, selfTopic);

        if (typeof ms === 'number') {
          announceIntervals[i] = ms;
        }

        announceTimeouts[i] = setTimeout(
          () => queueAnnounce(relay, i),
          announceIntervals[i]
        );
      };

      unsubFns.forEach(async (didSub, i) => {
        await didSub;
        queueAnnounce(await initPromises[i], i);
      });
    });

    let onPeerConnect = noOp;

    occupiedRooms[appId] ||= {};

    return (occupiedRooms[appId][roomId] = room(
      f => (onPeerConnect = f),
      id => delete connectedPeers[id],
      () => {
        delete occupiedRooms[appId][roomId];
        didLeave = true;
        announceTimeouts.forEach(clearTimeout);
        unsubFns.forEach(async f => (await f)());
        // SST: only with the last room, and free the pooled peer connections
        if (!Object.values(occupiedRooms).some(rooms => Object.keys(rooms).length)) {
          clearInterval(offerCleanupTimer);
          offerPool.splice(0).forEach(peer => peer.destroy());
        }
      }
    ))
  }
};

const defaultRedundancy = 5;
const tag = 'x';
const eventMsgType = 'EVENT';
const privateKey = utils.randomPrivateKey();
const publicKey = toHex(schnorr.getPublicKey(privateKey));
const subIdToTopic = {};
const msgHandlers = {};
const kindCache = {};

const now = () => Math.floor(Date.now() / 1000);

const topicToKind = topic =>
  (kindCache[topic] ??= strToNum(topic, 10_000) + 20_000);

const createEvent = async (topic, content) => {
  const payload = {
    kind: topicToKind(topic),
    content,
    pubkey: publicKey,
    created_at: now(),
    tags: [[tag, topic]]
  };

  const id = toHex(
    new Uint8Array(
      await crypto.subtle.digest(
        'SHA-256',
        encodeBytes(
          toJson([
            0,
            payload.pubkey,
            payload.created_at,
            payload.kind,
            payload.tags,
            payload.content
          ])
        )
      )
    )
  );

  return toJson([
    eventMsgType,
    {
      ...payload,
      id,
      sig: toHex(await schnorr.sign(id, privateKey))
    }
  ])
};

const subscribe = (subId, topic) => {
  subIdToTopic[subId] = topic;
  return toJson([
    'REQ',
    subId,
    {
      kinds: [topicToKind(topic)],
      since: now(),
      ['#' + tag]: [topic]
    }
  ])
};

const unsubscribe = subId => {
  delete subIdToTopic[subId];
  return toJson(['CLOSE', subId])
};

const joinRoom = strategy({
  init: config =>
    getRelays(config, defaultRelayUrls, defaultRedundancy).map(url => {
      const client = makeSocket(url, data => {
        // SST: not every server in the list speaks nostr (e.g. BitTorrent trackers answer with an object)
        let msg;
        try {
          msg = fromJson(data);
        } catch {}
        if (!Array.isArray(msg)) {
          if (!client.didWarn) {
            client.didWarn = true;
            console.warn(`${libName}: ${url} is not a nostr relay, it answered: ${String(data).slice(0, 200)}`);
          }
          return
        }
        const [msgType, subId, payload, relayMsg] = msg;

        if (msgType !== eventMsgType) {
          const prefix = `${libName}: relay failure from ${client.url} - `;

          if (msgType === 'NOTICE') {
            console.warn(prefix + subId);
          } else if (msgType === 'OK' && !payload) {
            console.warn(prefix + relayMsg);
          }
          return
        }

        msgHandlers[subId]?.(subIdToTopic[subId], payload.content);
      // SST: a relay forgets all subscriptions with the socket, so repeat them on every open
      }, client => client.subs.forEach((topic, subId) => client.send(subscribe(subId, topic))));

      return client.ready
    }),

  subscribe: (client, rootTopic, selfTopic, onMessage) => {
    const rootSubId = genId(64);
    const selfSubId = genId(64);

    msgHandlers[rootSubId] = msgHandlers[selfSubId] = (topic, data) =>
      onMessage(topic, data, async (peerTopic, signal) =>
        client.send(await createEvent(peerTopic, signal))
      );

    client.subs.set(rootSubId, rootTopic);
    client.subs.set(selfSubId, selfTopic);
    client.wake();
    client.send(subscribe(rootSubId, rootTopic));
    client.send(subscribe(selfSubId, selfTopic));

    return () => {
      client.send(unsubscribe(rootSubId));
      client.send(unsubscribe(selfSubId));
      delete msgHandlers[rootSubId];
      delete msgHandlers[selfSubId];
      client.subs.delete(rootSubId);
      client.subs.delete(selfSubId);
      if (!client.subs.size) client.sleep(); // SST: don't leak the socket
    }
  },

  announce: async (client, rootTopic) =>
    client.send(await createEvent(rootTopic, toJson({peerId: selfId})))
});

const defaultRelayUrls = [ // SST: Manually added Environment.trackers concat
  'eu.purplerelay.com',
  'ftp.halifax.rwth-aachen.de/nostr',
  'multiplexer.huszonegy.world',
  'nostr.cool110.xyz',
  'nostr.data.haus',
  'nostr.grooveix.com',
  'nostr.huszonegy.world',
  'nostr.mom',
  'nostr.sathoarder.com',
  'nostr.vulpem.com',
  'relay.fountain.fm',
  'relay.nostraddress.com',
  'relay.nostromo.social',
  'relay.snort.social',
  'relay.verified-nostr.com',
  'yabu.me/v2'
].concat(Environment.trackers
    ? Environment.trackers
    : []
  ).map(url => url.includes('://')
  ? url
  : 'wss://' + url
);

export { joinRoom, selfId, defaultRelayUrls }
